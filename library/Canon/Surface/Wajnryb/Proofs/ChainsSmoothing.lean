/-
Chains of curves made smooth and transverse; their complement is a plane.
-/
import Canon.Surface.Wajnryb.Proofs.ChainsCrossings
import Canon.Bridge.Proofs.Surface.DehnLickorish.ChainDisc
import Canon.Bridge.Proofs.Surface.DehnLickorish.Transfer
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Surface.Intersection

/-!
# Smoothing a chain of curves

A topological chain of curves on a closed smooth surface is smooth and transverse in some smooth
structure, and the identity is isotopic to a diffeomorphism from that structure to the given one.
So an ambient isotopy makes the chain smooth and transverse.  The complement of a chain of `2 g`
curves on a closed oriented surface of genus `g` is therefore a plane.

## Main results

* `Surface.IsCurveChain.exists_smooth`: the isotopy.
* `Surface.IsCurveChain.nonempty_homeomorph_compl`: the complement of a full chain is a plane.
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Surface

/-- A space regarded as a second copy of itself, to carry a second smooth structure. -/
def SurfaceCopy (S : Type*) : Type _ :=
  S

instance {S : Type*} [h : TopologicalSpace S] : TopologicalSpace (SurfaceCopy S) := h

instance {S : Type*} [TopologicalSpace S] [h : T2Space S] : T2Space (SurfaceCopy S) := h

instance {S : Type*} [TopologicalSpace S] [h : CompactSpace S] : CompactSpace (SurfaceCopy S) := h

/-- A chart in which two curves run at unit speeds along the two axes shows them transverse
there. -/
theorem span_velocity_eq_top {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] {γ δ : Canon.SimpleClosedCurve (𝓡 2) S}
    {χ : S → ℂ} {s t η : ℝ} (hη : η ≠ 0) (hst : δ t = γ s)
    (hχ : MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s))
    (hbij : Bijective (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s)))
    (hγ : ∀ᶠ u in 𝓝 (0 : ℝ), χ (γ (s + u)) = (u : ℂ))
    (hδ : ∀ᶠ u in 𝓝 (0 : ℝ), χ (δ (t + u)) = ((η * u : ℝ) : ℂ) * Complex.I) :
    Submodule.span ℝ {γ.velocity s,
      (show TangentSpace (𝓡 2) (γ s) from δ.velocity t)} = ⊤ := by
  have hshift : ∀ r : ℝ, Tendsto (fun x : ℝ => x - r) (𝓝 r) (𝓝 0) := fun r => by
    simpa using (continuous_sub_right r).tendsto r
  have key : ∀ (α : Canon.SimpleClosedCurve (𝓡 2) S) (r : ℝ) (w : ℂ),
      MDifferentiableAt (𝓡 2) 𝓘(ℝ, ℂ) χ (α r) →
      (∀ᶠ u in 𝓝 (0 : ℝ), χ (α (r + u)) = (u : ℂ) * w) →
      mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (α r) (α.velocity r) = w := by
    intro α r w hd hev
    have hlin : HasFDerivAt (fun x : ℝ => ((x - r : ℝ) : ℂ) * w)
        (Complex.ofRealCLM.smulRight w) r := by
      have h := (Complex.ofRealCLM.hasFDerivAt.comp r
        ((hasFDerivAt_id r).sub_const r)).mul_const' w
      refine h.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
      simp
    have heq : (fun x : ℝ => ((x - r : ℝ) : ℂ) * w) =ᶠ[𝓝 r] χ ∘ α.toFun := by
      filter_upwards [(hshift r).eventually hev] with x hx
      rw [add_sub_cancel] at hx
      exact hx.symm
    have h2 := (hlin.congr_of_eventuallyEq heq.symm).hasMFDerivAt
    have hcomp := hd.hasMFDerivAt.comp r
      (α.contMDiff_toFun.mdifferentiableAt (by simp)).hasMFDerivAt
    have := DFunLike.congr_fun (hasMFDerivAt_unique hcomp h2) (1 : ℝ)
    refine this.trans ?_
    show Complex.ofRealCLM.smulRight w (1 : ℝ) = w
    simp
  have e1 := key γ s 1 hχ (hγ.mono fun u hu => by rw [hu, mul_one])
  have e2 := key δ t ((η : ℂ) * Complex.I) (by rw [hst]; exact hχ) (hδ.mono fun u hu => by
    rw [hu]; push_cast; ring)
  rw [hst] at e2
  refine eq_top_iff.2 fun v _ => Submodule.mem_span_pair.2
    ⟨(mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s) v : ℂ).re,
      (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s) v : ℂ).im / η, ?_⟩
  apply hbij.1
  set L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := mfderiv (𝓡 2) 𝓘(ℝ, ℂ) χ (γ s) with hL
  have hlin : ∀ a b : EuclideanSpace ℝ (Fin 2), L a = 1 → L b = (η : ℂ) * Complex.I →
      L ((L v).re • a + ((L v).im / η) • b) = L v := fun a b ha hb => by
    rw [map_add, map_smul, map_smul, ha, hb]
    refine Complex.ext ?_ ?_ <;> simp [hη]
  exact hlin _ _ e1 e2

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S]

/-- **An ambient isotopy makes a chain smooth and transverse.** -/
theorem IsCurveChain.exists_smooth {c : ℕ → Set S} {n : ℕ} (hn : 1 ≤ n)
    (hc : IsCurveChain fun i : Fin n => c (i + 1)) :
    ∃ (k : S ≃ₜ S) (γ : ℕ → Canon.SimpleClosedCurve (𝓡 2) S),
      Canon.AreIsotopic (Homeomorph.refl S) k ∧ Canon.IsTransverseChain γ n ∧
      ∀ i, 1 ≤ i → i ≤ n → (γ i).range = k '' c i := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hX : Canon.HasPlaneCharts S := fun x => by
    obtain ⟨Φ, hΦ⟩ := Canon.exists_complexChart x
    exact ⟨Φ.toOpenPartialHomeomorph, hΦ⟩
  obtain ⟨D, hD, hfst, hsnd, -, -⟩ := hc.exists_axisCrossings
  have hXc : Canon.HasPlaneCharts (SurfaceCopy S) := hX
  let D' : Canon.AxisCrossings (SurfaceCopy S) (Fin (m + 1)) (Fin m) := D
  obtain ⟨cs, hman, γ, hγr, hγ⟩ := D'.exists_smoothing hXc
  obtain ⟨Φ, hΦ⟩ := Canon.exists_diffeomorph_areIsotopic
    (show SurfaceCopy S ≃ₜ S from Homeomorph.refl S)
  have htrans : ∀ k : Fin m, (γ k.castSucc).IsTransverse (γ k.succ) := by
    intro k s t hst
    obtain ⟨ha, hb, hsm, hbij, hu, hv⟩ := hγ k
    rw [show D'.fst k = k.castSucc from hfst k] at ha hbij hu hsm
    rw [show D'.snd k = k.succ from hsnd k] at hb hv
    rw [show D'.fst k = k.castSucc from hfst k] at hb
    have hmem : γ k.castSucc s ∈ range (D'.curve k.castSucc) ∩ range (D'.curve k.succ) :=
      ⟨hγr k.castSucc ▸ mem_range_self _, hγr k.succ ▸ hst ▸ mem_range_self _⟩
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hmem
    obtain ⟨l, hl, hl'⟩ := D'.exists_crossing _ _ (Fin.ext_iff.not.2 (by simp)) x y
      (hx.trans hy.symm)
    obtain rfl : l = k := by
      rcases hl' with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exact Fin.castSucc_injective _ ((hfst l).symm.trans h1)
      · have e1 := congrArg Fin.val ((hfst l).symm.trans h1)
        have e2 := congrArg Fin.val ((hsnd l).symm.trans h2)
        simp at e1 e2
        omega
    rw [show D'.fst l = l.castSucc from hfst l] at hl
    obtain ⟨N, rfl⟩ := (γ l.castSucc).injective_mod (D'.fstTime l) s
      (ha.trans (hl.trans hx))
    obtain ⟨M, rfl⟩ := (γ l.succ).injective_mod (D'.sndTime l) t
      (hb.trans ((hl.trans hx).trans hst))
    rw [Canon.SimpleClosedCurve.velocity_add_int, Canon.SimpleClosedCurve.velocity_add_int]
    have hd := (hsm.self_of_nhds.mdifferentiableAt (by simp))
    rw [← ha] at hd hbij
    exact span_velocity_eq_top (χ := D'.chart l)
      (by rcases D'.sign_eq l with e | e <;> simp [e]) (hb.trans ha.symm) hd hbij hu hv
  let cl : ℕ → Fin (m + 1) := fun i => ⟨min (i - 1) m, by omega⟩
  have hcl : ∀ k : Fin (m + 1), cl (k + 1) = k := fun k => Fin.ext (by simp [cl]; omega)
  have hpre : ∀ i, 1 ≤ i → i ≤ m + 1 → (γ (cl i)).range = c i := fun i h1 hin => by
    obtain ⟨k, rfl⟩ : ∃ k : Fin (m + 1), i = k + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [hcl]
    exact (hγr k).trans (hD k)
  have hr : ∀ i, 1 ≤ i → i ≤ m + 1 → ((γ (cl i)).mapDiffeomorph Φ).range = Φ '' c i :=
    fun i h1 hin => by rw [Canon.SimpleClosedCurve.range_mapDiffeomorph, hpre i h1 hin]
  refine ⟨(Φ.toHomeomorph : S ≃ₜ S), fun i => (γ (cl i)).mapDiffeomorph Φ, hΦ,
    ⟨fun i h1 hin => ?_, fun i h1 hin => ?_, fun i j h1 hij hjn => ?_⟩, fun i h1 hin => hr i h1 hin⟩
  · obtain ⟨k, rfl⟩ : ∃ k : Fin m, i = k + 1 := ⟨⟨i - 1, by omega⟩, by simp; omega⟩
    rw [show cl (k + 1) = k.castSucc from hcl k.castSucc,
      show cl (k + 1 + 1) = k.succ from hcl k.succ]
    exact (htrans k).mapDiffeomorph Φ
  · rw [Canon.SimpleClosedCurve.range_mapDiffeomorph, Canon.SimpleClosedCurve.range_mapDiffeomorph,
      ← image_inter (f := ⇑Φ) Φ.injective,
      ncard_image_of_injective _ (f := ⇑Φ) Φ.injective, hpre i h1 (by omega),
      hpre (i + 1) (by omega) hin]
    obtain ⟨φ, -, h, -⟩ := hc.crossOnce ⟨i - 1, by omega⟩ ⟨i, by omega⟩ (by simp; omega)
    simp only [show i - 1 + 1 = i by omega] at h
    exact (congrArg ncard h).trans (ncard_singleton _)
  · rw [Canon.SimpleClosedCurve.range_mapDiffeomorph, Canon.SimpleClosedCurve.range_mapDiffeomorph,
      disjoint_image_iff (f := ⇑Φ) Φ.injective, hpre i h1 (by omega), hpre j (by omega) hjn]
    have h := hc.disjoint ⟨i - 1, by omega⟩ ⟨j - 1, by omega⟩ (by simp; omega)
    simp only [show i - 1 + 1 = i by omega, show j - 1 + 1 = j by omega] at h
    exact h

/-- **The complement of a full chain is a plane.** -/
theorem IsCurveChain.nonempty_homeomorph_compl {g : ℕ} (Sg : ClosedOriented S g) (hg : 1 ≤ g)
    {c : ℕ → Set S} (hc : IsCurveChain fun i : Fin (2 * g) => c (i + 1)) :
    Nonempty (ℂ ≃ₜ ↥(⋃ i ∈ Finset.Icc 1 (2 * g), c i)ᶜ) := by
  obtain ⟨k, γ, -, hchain, hγ⟩ := hc.exists_smooth (by omega)
  obtain ⟨T, Ψ, -, hT⟩ := Sg.exists_model_other
  have := hT.connectedSpace
  have hcard : Canon.homTwoCard T.carrier = 2 ^ (2 * g) := by
    obtain ⟨φ, -⟩ := Canon.StandardSurface.exists_diffeomorph_of_isSurfaceOfType T hT
    exact (Canon.homTwoCard_congr φ.toHomeomorph).trans
      (Canon.StandardSurface.homTwoCard_surface g)
  let δ : ℕ → Canon.SimpleClosedCurve (𝓡 2) T.carrier := fun i => (γ i).mapDiffeomorph Ψ
  have hδ : Canon.IsTransverseChain δ (2 * g) := by
    refine ⟨fun i h1 hin => (hchain.isTransverse i h1 hin).mapDiffeomorph Ψ, fun i h1 hin => ?_,
      fun i j h1 hij hjn => ?_⟩ <;>
      simp only [δ, Canon.SimpleClosedCurve.range_mapDiffeomorph]
    · rw [← image_inter (f := ⇑Ψ) Ψ.injective,
        ncard_image_of_injective _ (f := ⇑Ψ) Ψ.injective]
      exact hchain.ncard_inter i h1 hin
    · exact disjoint_image_of_injective Ψ.injective (hchain.disjoint i j h1 hij hjn)
  obtain ⟨e⟩ := hδ.nonempty_homeomorph_complex hg hcard
  let H : S ≃ₜ T.carrier := k.trans Ψ.toHomeomorph
  have himg : H '' (⋃ i ∈ Finset.Icc 1 (2 * g), c i) = Canon.chainSupport δ (2 * g) := by
    simp only [Canon.chainSupport, image_iUnion₂]
    refine iUnion₂_congr fun i hi => ?_
    rw [Finset.mem_Icc] at hi
    simp only [δ, Canon.SimpleClosedCurve.range_mapDiffeomorph, hγ i hi.1 hi.2, image_image]
    rfl
  refine ⟨e.trans (Homeomorph.subtype H fun x => ?_).symm⟩
  rw [mem_compl_iff, mem_compl_iff, ← himg, H.injective.mem_set_image]

end Surface
