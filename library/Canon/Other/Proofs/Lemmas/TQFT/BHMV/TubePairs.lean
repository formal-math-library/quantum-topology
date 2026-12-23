import Canon.Other.Proofs.Lemmas.Manifold.Surgery.ShrinkTube
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.Pieces
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.GluingCores
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.MeridianPairErasure

/-!
# Meridian pairs in tubes of a link in space

Some components of a link in space, with open tubes around them, and small meridians of them
framed along the components, all threaded by the Kirby colour of level `p`, are erased beside any
link off the tubes, each pair for the factor `η⁻²`.

## Main results

* `Canon.SolidTorus.tangentMap_onSolidTorus_coverPoint`
* `Canon.Link.IsOpenTubeFamily.exists_meridianPairs`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon

namespace SolidTorus

open Link (onSolidTorus)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {θ : Fin n → ℝ × ℂ → M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point and a vector of the cover seen through a tube. -/
theorem tangentMap_onSolidTorus_coverPoint (h : IsTubeSystem θ) (i : Fin n) (x w : ℝ × ℂ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (onSolidTorus (θ i)) (coverPoint x w) =
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨(x.1 / (2 * π), x.2), (w.1 / (2 * π), w.2)⟩ := by
  let l : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    ((2 * π)⁻¹ • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hl : ∀ y, l y = (y.1 / (2 * π), y.2) := fun y =>
    Prod.ext (by simp [l, div_eq_inv_mul]) rfl
  have he : onSolidTorus (θ i) ∘ cover = θ i ∘ l := funext fun y => by
    show onSolidTorus (θ i) (cover y) = θ i (l y)
    rw [hl, ← Link.onSolidTorus_tubeCover (h.periodic i) (y.1 / (2 * π), y.2)]
    refine congrArg _ (Prod.ext ?_ rfl)
    show Circle.exp y.1 = Circle.exp (2 * π * (y.1 / (2 * π)))
    rw [mul_div_cancel₀ _ (by positivity : (2 * π) ≠ 0)]
  rw [coverPoint, ← tangentMap_comp_at _
    ((h.isLocalDiffeomorph_onSolidTorus i).contMDiff.mdifferentiableAt (by simp))
    (contMDiff_cover.mdifferentiableAt (by simp)), he, tangentMap_comp_at _
    ((h.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp))
    l.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i)) (Bundle.TotalSpace.ext (hl x) ?_)
  refine heq_of_eq ?_
  show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) l x w = _
  rw [mfderiv_eq_fderiv, l.fderiv]
  exact hl w

end SolidTorus

namespace Link.IsOpenTubeFamily

open SolidTorus (coverPoint windingCurve windingFraming coreMeridian)

/-- The core band and the meridian band of a tube, the parameters of the tube reflected or not. -/
theorem exists_pair_bands {n : ℕ} {θ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (hθ : IsTubeSystem θ) (i : Fin n) {A : (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ}
    (hA : A = ContinuousLinearEquiv.refl ℝ _ ∨ A = coreReflection)
    (hs : IsTubeSystem fun _ : Fin 1 => θ i ∘ A) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ t,
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (onSolidTorus (θ i ∘ A))
          ((coreMeridian 1 one_pos).band (0 : Fin 2) t) =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨(s * t, 0), ((0 : ℝ), (1 : ℂ))⟩ ∧
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (onSolidTorus (θ i ∘ A))
          ((coreMeridian 1 one_pos).band (1 : Fin 2) t) =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨(0, unitPoint t), (s / (2 * π), (0 : ℂ))⟩ := by
  have key : ∀ x w, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (onSolidTorus (θ i ∘ A))
      (coverPoint x w) = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i)
        ⟨A (x.1 / (2 * π), x.2), A (w.1 / (2 * π), w.2)⟩ := fun x w => by
    refine (SolidTorus.tangentMap_onSolidTorus_coverPoint hs 0 x w).trans ?_
    refine (tangentMap_comp_at (f := (A : ℝ × ℂ → ℝ × ℂ)) _
      ((hθ.isLocalDiffeomorph i).contMDiff.mdifferentiableAt (by simp))
      A.differentiableAt.mdifferentiableAt).trans ?_
    refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i)) (Bundle.TotalSpace.ext rfl ?_)
    refine heq_of_eq ?_
    show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (A : ℝ × ℂ → ℝ × ℂ) _ _ = _
    rw [mfderiv_eq_fderiv, A.fderiv]
    rfl
  have hband : ∀ (k : Fin 2) t, (coreMeridian 1 one_pos).band k t =
      coverPoint (![windingCurve 1 0 0, windingCurve 0 1 1] k t)
        (![windingFraming 0 0 1, windingFraming 1 1 ((0 : ℝ) : ℂ)] k t) := fun _ _ => rfl
  have hu : ∀ t, SolidTorus.turn 1 t = unitPoint t := fun t => by
    simp only [SolidTorus.turn, unitPoint, Circle.coe_exp]
    push_cast
    ring_nf
  have hq : ∀ a b a' b' : ℝ × ℂ, a = a' → b = b' →
      tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨a, b⟩ =
        tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (θ i) ⟨a', b'⟩ := by
    rintro _ _ _ _ rfl rfl
    rfl
  have h0 : ∀ t, SolidTorus.turn 0 t = 1 := fun t => by simp [SolidTorus.turn]
  rcases hA with rfl | rfl
  · refine ⟨1, .inl rfl, fun t => ⟨?_, ?_⟩⟩ <;> rw [hband, key] <;>
      refine hq _ _ _ _ ?_ ?_ <;> simp [windingCurve, windingFraming, h0, hu]
  · refine ⟨-1, .inr rfl, fun t => ⟨?_, ?_⟩⟩ <;> rw [hband, key] <;>
      refine hq _ _ _ _ ?_ ?_ <;> simp [windingCurve, windingFraming, h0, hu, neg_div]

open SkeinModule in
/-- Meridians of some components of a link with tubes in space, framed along the components, with
the erasing of the pairs beside any link off those tubes. -/
theorem exists_meridianPairs {K : Link} {τ : Fin K.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
    (h : K.IsOpenTubeFamily τ) {n : ℕ} (ι : Fin n → Fin K.numComponents) (hι : Injective ι)
    {p : ℕ} {a : ℂˣ} (hp : 3 ≤ p) (ha : IsPrimitiveRoot (a : ℂ) (2 * p)) :
    ∃ (m : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (em : Fin n ≃ Fin m.numComponents)
      (s : Fin n → ℝ), (∀ j, s j = 1 ∨ s j = -1) ∧
      (∀ j t, m.band (em j) t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ (ι j))
        ⟨(0, unitPoint t), (s j / (2 * π), (0 : ℂ))⟩) ∧
      ∀ (S : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (P : Fin S.numComponents → Polynomial ℂ),
        (∀ j q, τ (ι j) q ∉ S.image) →
        ∀ (Z : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
          (Q : Fin Z.numComponents → Polynomial ℂ),
          Z.support = S.support ∪ m.support ∪ (⋃ j, range fun t : ℝ =>
            (⟨K.curve (ι j) t, Link.tubeVector τ (ι j) t⟩ : TangentBundle (𝓡 3) _)) →
          (∀ i k t, Z.curve i 0 = S.curve k t → Q i = P k) →
          (∀ i, Z.curve i 0 ∉ S.image → Q i = Skein.levelKirbyColour a p) →
          threadEach (standardOrientation 3) a Z Q =
            ((LinkDiagram.so3Eta p a ^ 2)⁻¹) ^ n • threadEach (standardOrientation 3) a S P := by
  let A : Fin n → (ℝ × ℂ) ≃L[ℝ] ℝ × ℂ := fun j => IsSurgeryGluing.positiveReflection (τ (ι j))
  let θ : Fin n → Circle × ℂ → EuclideanSpace ℝ (Fin 3) := fun j =>
    onSolidTorus (τ (ι j) ∘ A j)
  have hpos := IsSurgeryGluing.isTubeSystem_positive h
  have hθd : ∀ j, IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (θ j) := fun j =>
    hpos.isLocalDiffeomorph_onSolidTorus (ι j)
  have hθo : ∀ j, IsOrientationPreserving SolidTorus.orientation (standardOrientation 3) (θ j) :=
    fun j => hpos.isOrientationPreserving_onSolidTorus
      (IsSurgeryGluing.preservesOrientationAt_positive h (ι j))
  have hθi : ∀ j, Injective (θ j) := fun j => hpos.injective_onSolidTorus (ι j)
  have hθr : ∀ j, range (θ j) ⊆ range (τ (ι j)) := fun j => by
    rintro _ ⟨q, rfl⟩
    exact mem_range_self _
  have hθp : Pairwise fun i j => Disjoint (range (θ i)) (range (θ j)) := fun i j hij =>
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨q, rfl⟩ := hθr i hx
      obtain ⟨q', e⟩ := hθr j hx'
      exact hij (hι (h.eq_imp _ _ _ _ e).1.symm)
  let Kj : Fin n → FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := fun j =>
    (coreMeridian 1 one_pos).map (hθd j).contMDiff (hθi j) (hθo j).injective_mfderiv
  have hKd : Pairwise fun i j => Disjoint (Kj i).image (Kj j).image := fun i j hij =>
    ((hθp hij).mono (by rw [FramedLink.image_map]; exact image_subset_range _ _)
      (by rw [FramedLink.image_map]; exact image_subset_range _ _))
  choose s hs hsb using fun j => exists_pair_bands h.isTubeSystem (ι j) (A := A j)
    (IsSurgeryGluing.positiveReflection_eq _)
    { isLocalDiffeomorph := fun _ => hpos.isLocalDiffeomorph (ι j)
      periodic := fun _ => hpos.periodic (ι j)
      eq_imp := fun _ _ x y e =>
        ⟨Subsingleton.elim _ _, (hpos.eq_imp (ι j) (ι j) x y e).2⟩ }
  obtain ⟨m, em, hm⟩ := FramedLink.exists_of_components Kj (fun _ => (1 : Fin 2)) hKd
  refine ⟨m, em, s, hs, fun j t => (congrFun (hm j) t).trans (hsb j t).2,
    fun S P hS Z Q hZ hQS hQω => ?_⟩
  obtain ⟨C, eC, hC⟩ := FramedLink.exists_of_components Kj (fun _ => (0 : Fin 2)) hKd
  have hrC : ∀ j, (range fun t : ℝ => C.band (eC j) t) = range fun t : ℝ =>
      (⟨K.curve (ι j) t, Link.tubeVector τ (ι j) t⟩ : TangentBundle (𝓡 3) _) := fun j => by
    have he : ∀ t, tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (τ (ι j)) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ =
        (⟨K.curve (ι j) t, Link.tubeVector τ (ι j) t⟩ : TangentBundle (𝓡 3) _) := fun t =>
      Bundle.TotalSpace.ext (h.core _ t) (heq_of_eq (by
        show mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (τ (ι j)) (t, 0) _ = _
        rw [mfderiv_eq_fderiv]
        rfl))
    have hb : (fun t : ℝ => C.band (eC j) t) = fun t => (⟨K.curve (ι j) (s j * t),
        Link.tubeVector τ (ι j) (s j * t)⟩ : TangentBundle (𝓡 3) _) := funext fun t =>
      ((congrFun (hC j) t).trans (hsb j t).1).trans (he _)
    rw [hb]
    have : Surjective fun t : ℝ => s j * t := fun y => ⟨s j * y, by
      rcases hs j with e | e <;> simp [e]⟩
    exact this.range_comp fun t => (⟨K.curve (ι j) t, Link.tubeVector τ (ι j) t⟩ :
      TangentBundle (𝓡 3) _)
  have hCsupp : C.support = ⋃ j, range fun t : ℝ =>
      (⟨K.curve (ι j) t, Link.tubeVector τ (ι j) t⟩ : TangentBundle (𝓡 3) _) :=
    (eC.surjective.iUnion_comp fun i => range (C.band i)).symm.trans (iUnion_congr hrC)
  have hmem : ∀ j (k : Fin 2) t, ((Kj j).band k t).proj ∈ range (τ (ι j)) :=
    fun j k t => hθr j (mem_range_self _)
  have hCm : Disjoint C.image m.image := disjoint_left.2 fun x hx hx' => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    obtain ⟨k, u, hu⟩ := FramedLink.mem_image.1 hx'
    obtain ⟨j, rfl⟩ := eC.surjective i
    obtain ⟨j', rfl⟩ := em.surjective k
    rw [hC j, hm j'] at hu
    rcases eq_or_ne j j' with rfl | hj
    · exact absurd ((Kj j).isFramedLinkBand.injective _ _ _ _ hu).1
        (fun h => Nat.one_ne_zero (congrArg Fin.val h))
    · exact (hKd hj).notMem_of_mem_left ((Kj j).proj_band_mem_image (0 : Fin 2) t)
        (hu ▸ (Kj j').proj_band_mem_image (1 : Fin 2) u)
  have hoff : ∀ i t, ((C.union m hCm).band i t).proj ∉ S.image := fun i t hi => by
    induction i using Fin.addCases with
    | left i =>
      simp only [FramedLink.union, Fin.append_left] at hi
      obtain ⟨j, rfl⟩ := eC.surjective i
      rw [hC j] at hi
      obtain ⟨q, hq⟩ := hmem j 0 t
      exact hS j q (hq ▸ hi)
    | right i =>
      simp only [FramedLink.union, Fin.append_right] at hi
      obtain ⟨j, rfl⟩ := em.surjective i
      rw [hm j] at hi
      obtain ⟨q, hq⟩ := hmem j 1 t
      exact hS j q (hq ▸ hi)
  have hSW : Disjoint S.image (C.union m hCm).image := disjoint_right.2 fun x hx => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hx
    exact hoff i t
  let e : (Fin n × Fin 2) ⊕ Fin S.numComponents ≃
      Fin (S.union (C.union m hCm) hSW).numComponents :=
    (((((Equiv.prodComm _ _).trans ((finTwoEquiv.prodCongr (Equiv.refl (Fin n))).trans
      (Equiv.boolProdEquivSum (Fin n)))).trans ((eC.sumCongr em).trans finSumFinEquiv)).sumCongr
        (Equiv.refl (Fin S.numComponents))).trans (Equiv.sumComm _ _)).trans finSumFinEquiv
  have he0 : ∀ j, e (.inl (j, 0)) = Fin.natAdd _ (Fin.castAdd _ (eC j)) := fun j => by
    simp [e, finTwoEquiv]
    rfl
  have he1 : ∀ j, e (.inl (j, 1)) = Fin.natAdd _ (Fin.natAdd _ (em j)) := fun j => by
    simp [e, finTwoEquiv]
    rfl
  have hek : ∀ k, e (.inr k) = Fin.castAdd _ k := fun k => by
    simp [e]
    rfl
  have hb : ∀ j b t, (S.union (C.union m hCm) hSW).band (e (.inl (j, b))) t =
      (Kj j).band b t := fun j b t => by
    fin_cases b
    · exact ((congrArg (fun x => (S.union (C.union m hCm) hSW).band x t) (he0 j)).trans
        ((congrFun (Fin.append_right S.band (C.union m hCm).band _) t).trans
          (congrFun (Fin.append_left C.band m.band _) t))).trans (congrFun (hC j) t)
    · exact ((congrArg (fun x => (S.union (C.union m hCm) hSW).band x t) (he1 j)).trans
        ((congrFun (Fin.append_right S.band (C.union m hCm).band _) t).trans
          (congrFun (Fin.append_right C.band m.band _) t))).trans (congrFun (hm j) t)
  have hk : ∀ k t, (S.union (C.union m hCm) hSW).band (e (.inr k)) t = S.band k t := fun k t =>
    (congrArg (fun x => (S.union (C.union m hCm) hSW).band x t) (hek k)).trans
      (congrFun (Fin.append_left S.band (C.union m hCm).band k) t)
  rw [← threadEach_kirby_pairs hp ha one_pos θ (fun j => (hθd j).contMDiff) hθi hθo hθp S
    (fun j => disjoint_left.2 fun x hx hx' => by
      obtain ⟨q, rfl⟩ := hθr j hx'
      exact hS j q hx) P (S.union (C.union m hCm) hSW) e hb hk]
  refine threadEach_eq_of_support_eq ?_ _ _ fun i x t hx => ?_
  · rw [hZ, FramedLink.support_union, FramedLink.support_union, hCsupp,
      union_comm (⋃ j, _) m.support, union_assoc]
  · obtain ⟨⟨j, b⟩ | k, rfl⟩ := e.surjective x
    · rw [comp_apply, e.symm_apply_apply, Sum.elim_inl]
      refine hQω i fun hi => ?_
      obtain ⟨q, hq⟩ := hmem j b t
      exact hS j q (hq.trans ((hx.trans (congrArg (·.proj) (hb j b t))).symm) ▸ hi)
    · rw [comp_apply, e.symm_apply_apply, Sum.elim_inr]
      exact hQS i k t (hx.trans (congrArg (·.proj) (hk k t)))

end Link.IsOpenTubeFamily

end Canon

end
