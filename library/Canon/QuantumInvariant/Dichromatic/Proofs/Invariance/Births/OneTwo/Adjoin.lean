/-
One component adjoined to a surgery link.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.JoinTubes
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SphereSum.SumGluing

/-!
# One component adjoined to a surgery link

Let a manifold be surgery on a link and let a second one be the first with a loop from space
exchanged for a new core along a tube about that loop.  The second is then surgery on the link
with the loop, its exterior map being that of the first followed by the exchange.

## Main results

* `HandleCalculus.exists_adjoined_gluing`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology
open Canon

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {Y Y' : ClosedOrientedManifold 3} {F C : SpatialFramedLink}
  {τ : Fin F.numComponents → ℝ × ℂ → E3} {τC : Fin C.numComponents → ℝ × ℂ → E3}
  {ψ : SphereThree → Y.carrier} {σ : Fin F.numComponents → ℝ × ℂ → Y.carrier}

/-- **One component adjoined.**  If `ι` carries the manifold off the loop `C` onto another off the
new core `σC`, the tube about `C` being exchanged, the other manifold is surgery on `F` with `C`
and the exterior map is followed by `ι`. -/
theorem exists_adjoined_gluing (hC : C.numComponents = 1) (h : F.IsApart C)
    (hτ : F.toLink.HasTubeFramings τ F.framingNumber)
    (hτC : C.toLink.HasTubeFramings τC C.framingNumber) {D : Set E3} (hD : IsCompact D)
    (hDF : Disjoint D F.toLink.image) (hCD : ∀ j p, τC j p ∈ D)
    (g : F.toLink.IsSurgeryGluing Y.orientation τ ψ σ) (ι : Y.carrier → Y'.carrier)
    (hι : ∀ y, y ∉ ψ '' (toSphereThree '' C.toLink.image) →
      IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ ι y ∧
        PreservesOrientationAt Y.orientation Y'.orientation ι y)
    (hinj : InjOn ι (ψ '' (toSphereThree '' C.toLink.image))ᶜ)
    (σC : ℝ × ℂ → Y'.carrier)
    (hσd : ∀ p, IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ σC p)
    (hσp : ∀ t z, σC (t + 1, z) = σC (t, z))
    (hglue : ∀ j t u, ∀ r : ℝ, 0 < r →
      σC (t, r * unitPoint u) = ι (ψ (toSphereThree (τC j (u, r * unitPoint t)))))
    (hcore : ∀ s t, σC (s, 0) = σC (t, 0) → ∃ k : ℤ, t = s + k)
    (hnot : ∀ t, σC (t, 0) ∉ ι '' (ψ '' (toSphereThree '' C.toLink.image))ᶜ)
    (hcover : ∀ y, y ∈ ι '' (ψ '' (toSphereThree '' C.toLink.image))ᶜ ∨ ∃ t, σC (t, 0) = y) :
    ∃ (τ' : Fin (F.join C h).numComponents → ℝ × ℂ → E3)
      (σ' : Fin (F.join C h).numComponents → ℝ × ℂ → Y'.carrier),
      (F.join C h).toLink.HasTubeFramings τ' (F.join C h).framingNumber ∧
        (F.join C h).toLink.IsSurgeryGluing Y'.orientation τ' (ι ∘ ψ) σ' := by
  set Z : Set Y.carrier := ψ '' (toSphereThree '' C.toLink.image)
  have hDc : IsClosed D := hD.isClosed
  have hCsub : C.toLink.image ⊆ D := fun x hx => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact hτC.1.core j t ▸ hCD j _
  -- thin tubes
  choose δ hδ hthin using fun i => exists_radius_notMem (X := E3)
    (g.tubes.smooth i).continuous (g.tubes.periodic i) hDc
    fun t hm => disjoint_left.1 hDF (g.tubes.core i t ▸ hm) (mem_iUnion.2 ⟨i, t, rfl⟩)
  set τ₁ : Fin F.numComponents → ℝ × ℂ → E3 := fun i p => τ i (p.1, squeeze (δ i) p.2)
  have g₁ := g.shrink hδ
  have hτ₁ : F.toLink.HasTubeFramings τ₁ F.framingNumber := hτ.shrink hδ
  have hτ₁D : ∀ i p, τ₁ i p ∉ D := fun i p =>
    hthin i p.1 _ (norm_squeeze_lt (hδ i) p.2)
  have hJ := SpatialFramedLink.hasTubeFramings_join h hτ₁ hτC fun i j p q e =>
    hτ₁D i p (by rw [e]; exact hCD j q)
  -- points off the loop
  have hS : (F.join C h).toLink.sphereImage = F.toLink.sphereImage ∪ C.toLink.sphereImage := by
    rw [Link.sphereImage, SpatialFramedLink.image_join, image_union]
    rfl
  have hCF : ∀ q ∈ toSphereThree '' C.toLink.image, q ∉ F.toLink.sphereImage := by
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
    exact disjoint_left.1 hDF (hCsub hx) (toSphereThree_injective e ▸ hy)
  have hZ : ∀ q ∉ F.toLink.sphereImage, q ∉ C.toLink.sphereImage → ψ q ∉ Z := by
    rintro q hq hqC ⟨q', hq', e⟩
    exact hqC (g.exterior_injective (hCF q' hq') hq e ▸ hq')
  have hpre : ∀ q ∉ (F.join C h).toLink.sphereImage,
      q ∉ F.toLink.sphereImage ∧ ψ q ∉ Z := fun q hq => by
    rw [hS, mem_union, not_or] at hq
    exact ⟨hq.1, hZ q hq.1 hq.2⟩
  have hσZ : ∀ (i) (p : ℝ × ℂ), σ i (p.1, squeeze (δ i) p.2) ∉ Z := by
    rintro i ⟨t, z⟩ ⟨q, hq, e⟩
    rcases eq_or_ne z 0 with rfl | hz
    · exact g₁.core_notMem i t ⟨q, hCF q hq, e⟩
    obtain ⟨r, hr, u, rfl⟩ : ∃ r : ℝ, 0 < r ∧ ∃ u : ℝ, (r : ℂ) * unitPoint u = z := by
      refine ⟨‖z‖, norm_pos_iff.2 hz, Complex.arg z / (2 * Real.pi), ?_⟩
      rw [unitPoint, mul_div_cancel₀ _ (by positivity), Circle.coe_exp,
        Complex.norm_mul_exp_arg_mul_I]
    have e' := e.trans (g₁.gluing i t u r hr)
    have hout : toSphereThree (τ₁ i (u, (r : ℂ) * unitPoint t)) ∉ F.toLink.sphereImage := by
      rintro ⟨y, hy, ey⟩
      obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hy
      rw [← hτ₁.1.core l s] at ey
      obtain ⟨-, hz0, -⟩ := hτ₁.1.eq_imp _ _ _ _ (toSphereThree_injective ey)
      exact mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero _) hz0.symm
    obtain ⟨x, hx, rfl⟩ := hq
    exact hτ₁D i _ (toSphereThree_injective
      (g.exterior_injective (hCF _ (mem_image_of_mem _ hx)) hout e') ▸ hCsub hx)
  refine ⟨Fin.append τ₁ τC,
    Fin.append (fun i p => ι (σ i (p.1, squeeze (δ i) p.2))) (fun _ => σC), hJ,
    { tubes := hJ.1
      exterior_localDiffeomorph := fun q hq => (g.exterior_localDiffeomorph q (hpre q hq).1).comp
        (K := 𝓡 3) (P := Y'.carrier) (hι _ (hpre q hq).2).1
      exterior_injective := fun q hq q' hq' e => g.exterior_injective (hpre q hq).1 (hpre q' hq').1
        (hinj (hpre q hq).2 (hpre q' hq').2 e)
      exterior_oriented := ?_
      solid_localDiffeomorph := ?_
      solid_periodic := ?_
      gluing := ?_
      core_eq_imp := ?_
      core_notMem := ?_
      cover := ?_ }⟩
  · intro x hx
    obtain ⟨hxF, hxZ⟩ := hpre (toSphereThree x) fun h' =>
      hx (toSphereThree_injective.mem_set_image.1 h')
    have hd : MDifferentiableAt 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) x :=
      ((g.exterior_localDiffeomorph _ hxF).mdifferentiableAt (by simp)).comp x
        (contMDiff_toSphereThree.mdifferentiableAt (by simp))
    obtain ⟨hr, hp⟩ := (hι _ hxZ).2
    have hc : differential 𝓘(ℝ, E3) (𝓡 3) ((ι ∘ ψ) ∘ toSphereThree) x =
        (differential (𝓡 3) (𝓡 3) ι (ψ (toSphereThree x))).comp
          (differential 𝓘(ℝ, E3) (𝓡 3) (ψ ∘ toSphereThree) x) :=
      mfderiv_comp x ((hι _ hxZ).1.mdifferentiableAt (by simp)) hd
    rw [hc]
    exact (hp _).1 (g.exterior_oriented x fun h' => hxF (mem_image_of_mem _ h'))
  · intro i p
    induction i using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact (g₁.solid_localDiffeomorph i p).comp (K := 𝓡 3) (P := Y'.carrier) (hι _ (hσZ i p)).1
    | right j => rw [Fin.append_right]; exact hσd p
  · intro i t z
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact congrArg ι (g₁.solid_periodic i t z)
    | right j => simp only [Fin.append_right]; exact hσp t z
  · intro i t u r hr
    induction i using Fin.addCases with
    | left i => simp only [Fin.append_left]; exact congrArg ι (g₁.gluing i t u r hr)
    | right j => simp only [Fin.append_right]; exact hglue j t u r hr
  · intro i j s t e
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left l =>
        simp only [Fin.append_left] at e
        obtain ⟨rfl, hk⟩ := g₁.core_eq_imp i l s t (hinj (hσZ i (s, 0)) (hσZ l (t, 0)) e)
        exact ⟨rfl, hk⟩
      | right l =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd ⟨_, hσZ i (s, 0), e⟩ (hnot t)
    | right j' =>
      induction j using Fin.addCases with
      | left l =>
        simp only [Fin.append_left, Fin.append_right] at e
        exact absurd ⟨_, hσZ l (t, 0), e.symm⟩ (hnot s)
      | right l =>
        simp only [Fin.append_right] at e
        have : Subsingleton (Fin C.numComponents) := by rw [hC]; infer_instance
        exact ⟨congrArg _ (Subsingleton.elim j' l), hcore s t e⟩
  · intro i t
    rintro ⟨q, hq, e⟩
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left] at e
      exact g₁.core_notMem i t
        ⟨q, (hpre q hq).1, hinj (hpre q hq).2 (hσZ i (t, 0)) e⟩
    | right j =>
      simp only [Fin.append_right] at e
      exact hnot t ⟨_, (hpre q hq).2, e⟩
  · intro y
    rcases hcover y with ⟨z, hz, rfl⟩ | ⟨t, rfl⟩
    · rcases g₁.cover z with ⟨q, hq, rfl⟩ | ⟨i, t, rfl⟩
      · refine .inl ⟨q, ?_, rfl⟩
        rw [mem_compl_iff, hS, mem_union, not_or]
        exact ⟨hq, fun hqC => hz ⟨q, hqC, rfl⟩⟩
      · exact .inr ⟨Fin.castAdd _ i, t, by simp only [Fin.append_left]⟩
    · exact .inr ⟨Fin.natAdd _ ⟨0, by omega⟩, t, by simp only [Fin.append_right]⟩

end HandleCalculus

end
