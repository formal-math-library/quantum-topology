import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CentralFunctional
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SignTwist

/-!
# The shadow of the bracket beside Kirby coloured cores, twisted by a sign

Beside anything in space a knot threaded with `T_N` is the factor `-2`, so the bracket beside
Kirby coloured cores has the constant shadow `2`. It is not zero. Twisting a functional with that
shadow by a sign of the fundamental group gives one with twice the sign as shadow.

## Main results

* `Canon.Skein.hasShadowAlong_kirbyFunctional`
* `Canon.Skein.hasShadowAlong_comp_signTwist`
* `Canon.Skein.kirbyFunctional_ne_zero`
-/

noncomputable section

open Set Function
open Polynomial (aeval X)
open Canon.SolidTorus (coreComplement coreLink)
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M}

/-- A knot coloured by one beside a link is not there. -/
theorem SkeinModule.threadBeside_one {R : Type*} [CommRing R] [Nontrivial R] {A : Rˣ}
    (L K : FramedLink I M) (hd : Disjoint L.image K.image) :
    SkeinModule.threadBeside o A (1 : Polynomial R) L K hd = SkeinModule.mk o R A L := by
  let U : TopologicalSpace.Opens M := ⟨K.imageᶜ, K.isCompact_image.isClosed.isOpen_compl⟩
  have hU : Disjoint (U : Set M) K.image := disjoint_compl_left
  obtain ⟨L₀, hL₀⟩ := L.exists_map_subtypeVal_eq U fun x hx => hd.notMem_of_mem_left hx
  obtain rfl := (hL₀ Subtype.val_injective
    (o.isOrientationPreserving_restrict U).injective_mfderiv).symm
  have h := LinearMap.congr_fun (Skein.spectatorMap_one (R := R) (A := A) (o := o) hU)
    (SkeinModule.mk _ R A L₀)
  rwa [Skein.spectatorMap_mk, SkeinModule.map_mk] at h

namespace Skein

/-- A functional with the constant shadow `2` twisted by a sign has twice the sign as shadow. -/
theorem hasShadowAlong_comp_signTwist [PathConnectedSpace M] {x₀ : M} {A : ℂˣ} {N : ℕ}
    (σ : FundamentalGroup M x₀ →* ℤˣ) (U : TopologicalSpace.Opens M) (hN : Odd N)
    {φ : SkeinModule (o.restrict U) ℂ A →ₗ[ℂ] ℂ}
    (h : HasShadowAlong (Subtype.val : U → M) N (fun _ : FundamentalGroup M x₀ => (2 : ℂ)) φ) :
    HasShadowAlong (Subtype.val : U → M) N
      (fun g => 2 * (((σ g : ℤˣ) : ℤ) : ℂ)) (φ ∘ₗ signTwist_o σ o U A) := by
  intro L K hd hK g hg
  have hs : linkSign σ o U K = σ g := by
    have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
    refine Eq.trans ?_ (isLoopInvariant_id_intUnits.value_eq_loopValue (ρ := σ)
      (c := ⟨fun t => (K.curve ⟨0, by omega⟩ t).1, continuous_subtype_val.comp
        (K.contMDiff_curve _).continuous⟩) hg).symm
    refine (Fintype.prod_subsingleton _ (⟨0, by omega⟩ : Fin K.numComponents)).trans ?_
    exact congrArg (loopValue σ id) (ContinuousMap.ext fun t => rfl)
  rw [LinearMap.comp_apply, LinearMap.comp_apply,
    signTwist_threadBeside σ o U A (fun k => odd_of_coeff_chebyshevC_ne_zero hN) L K hd,
    ← Int.cast_smul_eq_zsmul ℂ, map_smul, h L K hd hK g hg, signTwist_mk, map_smul, hs,
    smul_eq_mul, smul_eq_mul]
  push_cast
  ring

omit [I.Boundaryless] in
/-- The twist by a sign is an involution. -/
theorem signTwist_signTwist [PathConnectedSpace M] {x₀ : M} {A : ℂˣ}
    (σ : FundamentalGroup M x₀ →* ℤˣ) (U : TopologicalSpace.Opens M)
    (x : SkeinModule (o.restrict U) ℂ A) :
    signTwist_o σ o U A (signTwist_o σ o U A x) = x := by
  suffices h : (signTwist_o σ o U A).comp (signTwist_o σ o U A) = LinearMap.id from
    LinearMap.congr_fun h x
  refine SkeinModule.hom_ext fun L => ?_
  rw [LinearMap.comp_apply, signTwist_mk, map_smul, signTwist_mk, smul_smul, ← Int.cast_mul,
    ← Units.val_mul, Int.units_mul_self]
  simp

variable {A : ℂˣ} {M : ℕ} {F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
  {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hU : Disjoint (U : Set _) F.image)

/-- The bracket beside Kirby coloured cores has the constant shadow `2`. -/
theorem hasShadowAlong_kirbyFunctional (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
    {Y : Type*} [TopologicalSpace Y] {y₀ : Y} (f : U → Y) :
    HasShadowAlong f (2 * M + 1) (fun _ : FundamentalGroup Y y₀ => (2 : ℂ))
      (kirbyFunctional A M hU) := by
  intro L K hd hK g _
  set Ω : Fin F.numComponents → Polynomial ℂ := fun _ => ProductToSum.evenKirbyColour A M
  show spaceBracket A (spectatorMap _ A hU Ω _) = -2 * spaceBracket A (spectatorMap _ A hU Ω _)
  rw [← SkeinModule.threadBeside_one (o := (standardOrientation 3).restrict U) L K hd,
    SkeinModule.threadBeside, SkeinModule.threadBeside]
  refine Eq.trans (congrArg (spaceBracket A) (spectatorMap_threadEach hU Ω (L.union K hd) _))
    (Eq.trans ?_ (congrArg (fun z => -2 * spaceBracket A z)
      (spectatorMap_threadEach hU Ω (L.union K hd) _)).symm)
  have : Subsingleton (Fin K.numComponents) := by rw [hK]; infer_instance
  set k : Fin (L.numComponents + K.numComponents + F.numComponents) :=
    Fin.castAdd F.numComponents (Fin.natAdd L.numComponents (⟨0, by omega⟩ : Fin K.numComponents))
  have hcol : ∀ T : Polynomial ℂ, Fin.append (Fin.append (fun _ : Fin L.numComponents => X)
      fun _ : Fin K.numComponents => T) Ω =
      update (Fin.append (Fin.append (fun _ : Fin L.numComponents => X)
        fun _ : Fin K.numComponents => 0) Ω) k T := fun T => by
    funext i
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases with
      | left i =>
        rw [update_of_ne fun e => by
          have := congrArg Fin.val e
          simp [k] at this
          omega]
        simp
      | right i =>
        rw [Fin.append_left, Fin.append_right, Subsingleton.elim i ⟨0, by omega⟩]
        exact (update_self (f := Fin.append (Fin.append (fun _ : Fin L.numComponents => X)
          fun _ : Fin K.numComponents => 0) Ω) k T).symm
    | right i =>
      rw [update_of_ne fun e => by
        have := congrArg Fin.val e
        simp [k] at this
        omega]
      simp
  have h := threadEach_chebyshev_mul_space (N := 2 * M + 1) ⟨M, rfl⟩ hA
    (((L.union K hd).map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
      ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv).union F
        (disjoint_image_val hU _)) k
    (Fin.append (Fin.append (fun _ : Fin L.numComponents => X)
      fun _ : Fin K.numComponents => 0) Ω) 1
  rw [mul_one] at h
  refine (congrArg (fun P => spaceBracket A (SkeinModule.threadEach _ A _ P))
    (hcol _)).trans (((congrArg (spaceBracket A) h).trans (map_smul _ _ _)).trans ?_)
  exact congrArg (fun P => -2 * spaceBracket A (SkeinModule.threadEach _ A _ P)) (hcol 1).symm

/-- If at each component the colour `1` can be replaced by the Kirby colour keeping the bracket
beside the link non-zero, the bracket beside the Kirby coloured link is not zero. -/
theorem kirbyFunctional_ne_zero
    (hstep : ∀ (c : Fin F.numComponents) (P : Fin F.numComponents → Polynomial ℂ), P c = 1 →
      (∃ v, spaceBracket A (spectatorMap (standardOrientation 3) A hU P v) ≠ 0) →
      ∃ v, spaceBracket A (spectatorMap (standardOrientation 3) A hU
        (update P c (ProductToSum.evenKirbyColour A M)) v) ≠ 0) :
    kirbyFunctional A M hU ≠ 0 := by
  classical
  let P : Finset (Fin F.numComponents) → Fin F.numComponents → Polynomial ℂ := fun S i =>
    if i ∈ S then ProductToSum.evenKirbyColour A M else 1
  have key : ∀ S, ∃ v, spaceBracket A (spectatorMap (standardOrientation 3) A hU (P S) v) ≠ 0 := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨SkeinModule.mk _ ℂ A (FramedLink.emptyLink (𝓡 3) U), ?_⟩
      rw [show P ∅ = fun _ => 1 from funext fun i => if_neg (Finset.notMem_empty i),
        spectatorMap_one, SkeinModule.map_mk,
        show spaceBracket A (SkeinModule.mk _ ℂ A _) = 1 from
          (SpaceBracket.spaceBracket_mk A _).trans
          (SpaceBracket.linkValue_of_numComponents_eq_zero A rfl)]
      exact one_ne_zero
    | insert c S hc ih =>
      rw [show P (insert c S) = update (P S) c (ProductToSum.evenKirbyColour A M) from
        funext fun i => by
          rcases eq_or_ne i c with rfl | hi
          · simp [P]
          · simp [P, hi]]
      exact hstep c _ (if_neg hc) ih
  obtain ⟨v, hv⟩ := key Finset.univ
  intro h
  refine hv ?_
  rw [show P Finset.univ = fun _ => ProductToSum.evenKirbyColour A M from
    funext fun i => if_pos (Finset.mem_univ i)]
  exact LinearMap.congr_fun h v

end Skein

end Canon

end
