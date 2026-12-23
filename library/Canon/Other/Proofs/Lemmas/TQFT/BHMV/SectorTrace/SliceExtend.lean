import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.Handle

/-!
# A slice of a handle beside any skein

The formula that turns the slices of a handle into a straight coloured strand is linear in what
lies beside them, so it holds for linear functionals of skeins that are given on links by the
values beside the slices and beside the strand.

## Main results

* `Canon.exists_apply_skein_eq_straight`
-/

noncomputable section

open Set Polynomial
open scoped Manifold ContDiff Topology

namespace Canon

open QuantumRep (puncturedOpens)
open SkeinModule (threadEach)

/-- Let a manifold be embedded in the punctured surface times the circle, off the time of the
peripheral slice. Then linear functionals of its skeins that read each link beside the slices of
the handle and beside the straight strand of colour `j` agree, up to a factor that is independent
of the colour and of the embedding. -/
theorem exists_apply_skein_eq_straight {r : ℕ} {a : ℂˣ} (hr : 3 ≤ r)
    (ha : IsPrimitiveRoot (a : ℂ) (4 * r)) (g : ℕ) (G S : ClosedOrientedManifold 2)
    (NG NS : ClosedOrientedManifold 3) [ConnectedSpace NG.carrier] [ConnectedSpace NS.carrier]
    (hG : IsSurfaceOfType (g + 1) 0 G.carrier) (hS : IsSurfaceOfType g 0 S.carrier)
    (dG : (G.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NG.carrier)
    (dS : (S.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ NS.carrier)
    (hdG : IsOrientationPreserving (G.orientation.prod TQFT.circleOrientation) NG.orientation dG)
    (hdS : IsOrientationPreserving (S.orientation.prod TQFT.circleOrientation) NS.orientation dS)
    (x₀ : S.carrier) (e : puncturedOpens ({x₀} : Finset S.carrier) → G.carrier)
    (he : ContMDiff (𝓡 2) (𝓡 2) ∞ e) (hei : Function.Injective e)
    (heo : IsOrientationPreserving (S.orientation.restrict (puncturedOpens {x₀})) G.orientation e)
    (c : SimpleClosedCurve (𝓡 2) (puncturedOpens ({x₀} : Finset S.carrier)))
    (hc : c.IsPeripheralAt x₀) (l : SimpleClosedCurve (𝓡 2) G.carrier)
    (hl : Disjoint l.range (range e)) (hln : IsConnected (l.range)ᶜ)
    (ΦG : SkeinModule NG.orientation ℂ a →ₗ[ℂ] ℂ) (ΦS : SkeinModule NS.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦG : ∀ (K : FramedLink (𝓡 3) NG.carrier) v,
      NG.IsPairValue (2 * r) a K v → v = ΦG (SkeinModule.mk NG.orientation ℂ a K))
    (hΦS : ∀ (K : FramedLink (𝓡 3) NS.carrier) v,
      NS.IsPairValue (2 * r) a K v → v = ΦS (SkeinModule.mk NS.orientation ℂ a K))
    (τc τl : Circle) {wc wl : EuclideanSpace ℝ (Fin 1)} (hwc : wc ≠ 0) (hwl : wl ≠ 0) :
    ∃ Λ : ℂ, Λ ≠ 0 ∧ ∀ {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
      [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {o : ManifoldOrientation I M}
      (f : M → puncturedOpens ({x₀} : Finset S.carrier) × Circle)
      (_ : ContMDiff I ((𝓡 2).prod (𝓡 1)) ∞ f) (_ : Function.Injective f)
      (_ : ∀ p, Function.Injective (mfderiv I ((𝓡 2).prod (𝓡 1)) f p)) (_ : ∀ p, (f p).2 ≠ τc)
      (CG : FramedLink (𝓡 3) NG.carrier) (hCG : CG.numComponents = 2)
      (_ : ∀ t, CG.band (Fin.cast hCG.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(e (c t), τc), ((0 : EuclideanSpace ℝ (Fin 2)), wc)⟩)
      (_ : ∀ t, CG.band (Fin.cast hCG.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dG
        ⟨(l t, τl), ((0 : EuclideanSpace ℝ (Fin 2)), wl)⟩)
      (v : EuclideanSpace ℝ (Fin 2)) (_ : v ≠ 0)
      (CS : FramedLink (𝓡 3) NS.carrier) (hCS : CS.numComponents = 1)
      (_ : ∀ t, CS.band (Fin.cast hCS.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) dS
        ⟨(x₀, Circle.exp (2 * Real.pi * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩)
      (j : ℕ), Even j → j ≤ r - 2 → ∀ π q : ℂ[X],
      (∀ i : ℕ, i ≤ r - 2 → π.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j then 1 else 0) →
      (∀ i : ℕ, i ≤ r - 2 → q.eval (GenusOneSpace.meridianEigenvalue a i) =
        if i = j / 2 then 1 else 0) →
      ∀ ΨG ΨS : SkeinModule o ℂ a →ₗ[ℂ] ℂ,
      (∀ (L : FramedLink I M) (LG : FramedLink (𝓡 3) NG.carrier)
          (hGd : Disjoint LG.image CG.image),
        LG.support = tangentMap I (𝓡 3) (dG ∘ Prod.map e id ∘ f) '' L.support →
        ΨG (SkeinModule.mk o ℂ a L) = ΦG (threadEach NG.orientation a (LG.union CG hGd)
          (Fin.append (fun _ => X) fun i => if (i : ℕ) = 0 then π else q))) →
      (∀ (L : FramedLink I M) (LS : FramedLink (𝓡 3) NS.carrier)
          (hSd : Disjoint LS.image CS.image),
        LS.support = tangentMap I (𝓡 3) (dS ∘ Prod.map Subtype.val id ∘ f) '' L.support →
        ΨS (SkeinModule.mk o ℂ a L) = ΦS (threadEach NS.orientation a (LS.union CS hSd)
          (Fin.append (fun _ => X) fun _ => Chebyshev.S ℂ (j : ℤ)))) →
      ∀ x, ΨG x = Λ * ΨS x := by
  obtain ⟨Λ, hΛ, h⟩ := exists_apply_slice_eq_straight hr ha g G S NG NS hG hS dG dS hdG hdS x₀ e he
    hei heo c hc l hl hln ΦG ΦS hΦG hΦS τc τl hwc hwl
  refine ⟨Λ, hΛ, ?_⟩
  intro E H M _ _ _ _ I _ _ _ _ o f hf hfi hfd hτ CG hCG hb₀ hb₁ v hv CS hCS hs j hje hj π q hπ hq
    ΨG ΨS hΨG hΨS x
  suffices hlink : ΨG = Λ • ΨS from LinearMap.congr_fun hlink x
  refine SkeinModule.hom_ext fun L => ?_
  have heG : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞
      (dG ∘ Prod.map e (id : Circle → Circle)) := dG.contMDiff.comp (he.prodMap contMDiff_id)
  have heS : ContMDiff ((𝓡 2).prod (𝓡 1)) (𝓡 3) ∞ (dS ∘ Prod.map
      (Subtype.val : puncturedOpens ({x₀} : Finset S.carrier) → S.carrier)
      (id : Circle → Circle)) :=
    dS.contMDiff.comp (contMDiff_subtype_val.prodMap contMDiff_id)
  let L' := L.map hf hfi hfd
  let LG := L'.map heG (dG.injective.comp (hei.prodMap Function.injective_id)) fun p =>
    ((hdG.comp (heo.prodMap (isOrientationPreserving_id TQFT.circleOrientation)
      (he.mdifferentiable (by simp)) mdifferentiable_id) (dG.mdifferentiable (by simp))
        ((he.prodMap contMDiff_id).mdifferentiable (by simp))).injective_mfderiv p)
  let LS := L'.map heS (dS.injective.comp (Subtype.val_injective.prodMap Function.injective_id))
    fun p => ((hdS.comp ((S.orientation.isOrientationPreserving_restrict _).prodMap
      (isOrientationPreserving_id TQFT.circleOrientation)
      ((contMDiff_subtype_val (n := ∞)).mdifferentiable (by simp)) mdifferentiable_id)
        (dS.mdifferentiable (by simp))
        (((contMDiff_subtype_val (n := ∞)).prodMap contMDiff_id).mdifferentiable
          (by simp))).injective_mfderiv p)
  -- the slices and the strand miss the moved link
  have hL' : ∀ p ∈ L'.image, p.2 ≠ τc := fun p hp => by
    rw [FramedLink.image_map] at hp
    obtain ⟨z, -, rfl⟩ := hp
    exact hτ z
  have hGd : Disjoint LG.image CG.image := by
    rw [FramedLink.image_map, disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hC
    obtain ⟨i, t, hi⟩ := FramedLink.mem_image.1 hC
    obtain ⟨i, rfl⟩ : ∃ k, i = Fin.cast hCG.symm k := ⟨Fin.cast hCG i, rfl⟩
    fin_cases i
    · exact hL' p hp (congrArg Prod.snd
        (dG.injective ((congrArg (·.proj) (hb₀ t)).symm.trans hi))).symm
    · exact disjoint_left.1 hl ⟨t, rfl⟩ ⟨p.1, (congrArg Prod.fst
        (dG.injective ((congrArg (·.proj) (hb₁ t)).symm.trans hi))).symm⟩
  have hSd : Disjoint LS.image CS.image := by
    rw [FramedLink.image_map, disjoint_left]
    rintro _ ⟨p, -, rfl⟩ hC
    obtain ⟨i, t, hi⟩ := FramedLink.mem_image.1 hC
    obtain rfl : i = Fin.cast hCS.symm 0 := Fin.ext (by omega)
    exact p.1.2 (Finset.mem_singleton.2
      (congrArg Prod.fst (dS.injective ((congrArg (·.proj) (hs t)).symm.trans hi))).symm)
  show ΨG (SkeinModule.mk o ℂ a L) = Λ * ΨS (SkeinModule.mk o ℂ a L)
  rw [hΨG L LG hGd ?_, hΨS L LS hSd ?_]
  · exact h j hje hj π q hπ hq L' hL' LG CG hGd LS CS hSd (FramedLink.support_map _ _ _ _)
      (FramedLink.support_map _ _ _ _) hCG hb₀ hb₁ v hv hCS hs
  all_goals
    refine (FramedLink.support_map _ _ _ _).trans ?_
    rw [FramedLink.support_map]
  · exact image_image_tangentMap (fun w _ => hf.mdifferentiable (by simp) _)
      fun w _ => heS.mdifferentiable (by simp) _
  · exact image_image_tangentMap (fun w _ => hf.mdifferentiable (by simp) _)
      fun w _ => heG.mdifferentiable (by simp) _

end Canon
