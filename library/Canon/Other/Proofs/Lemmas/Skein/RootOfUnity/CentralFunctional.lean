import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreShellForm
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.CoreShadow
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.KirbyShell
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.ShadowTransport
import Canon.Other.Proofs.Lemmas.Skein.RootOfUnity.SpaceTransparency
import Canon.Other.Proofs.Lemmas.Skein.Slide.ColourVanishing

/-!
# The bracket beside a link threaded with the even Kirby colour

At a primitive root of unity of order `2 N`, `N = 2 M + 1`, the bracket of a skein beside a framed
link in space threaded with the even Kirby colour satisfies at each component the two relations
of filling its tube along the framing: the longitude is a trivial circle and the curve `(1, -1)`
is `-A³` times the meridian.

## Main results

* `Canon.Skein.kirbyFunctional`
* `Canon.Skein.exists_shellForm`
* `Canon.Skein.kirbyFunctional_relations`
* `Canon.Skein.exists_spectatorMap_evenKirbyColour_ne_zero`
-/

noncomputable section

open Set Function
open Polynomial (aeval X)
open Canon.SolidTorus (coreComplement coreUnion coreLink shearedCurve innerCore)
open Canon.Skein.SpaceBracket (spaceBracket)
open scoped Manifold ContDiff

namespace Canon.Skein

variable {A : ℂˣ}

/-- The bracket of a skein beside a link threaded with the Kirby colour of `M` even colours. -/
def kirbyFunctional (A : ℂˣ) (M : ℕ) {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hU : Disjoint (U : Set (EuclideanSpace ℝ (Fin 3))) F.image) :
    SkeinModule ((standardOrientation 3).restrict U) ℂ A →ₗ[ℂ] ℂ :=
  spaceBracket A ∘ₗ spectatorMap (standardOrientation 3) A hU
    fun _ => ProductToSum.evenKirbyColour A M

/-- Both contractions keep the framed core and shorten its framing by the same factor. -/
lemma tangentMap_tube_tube_coreLink (t : ℝ) :
    tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) (SolidTorus.tube ∘ SolidTorus.tube)
        ((coreLink 0).band (0 : Fin 1) t) =
      ⟨((coreLink 0).band (0 : Fin 1) t).proj,
        ((((√2)⁻¹ * (√2)⁻¹ : ℝ)) • modelVec (I := (𝓡 1).prod 𝓘(ℝ, ℂ))
          ((coreLink 0).band (0 : Fin 1) t).2 : EuclideanSpace ℝ (Fin 1) × ℂ)⟩ := by
  let b := (coreLink 0).band (0 : Fin 1) t
  let D := differential 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.cover
    (SolidTorus.windingCurve 1 0 0 t)
  have h1 : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.tube b =
      ⟨b.proj, ((√2)⁻¹ • modelVec (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) b.2 :
        EuclideanSpace ℝ (Fin 1) × ℂ)⟩ := by
    rw [SolidTorus.tangentMap_tube_coreLink t (0 : Fin 1)]
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show D (0, (((√2)⁻¹ : ℝ) : ℂ) * SolidTorus.turn 0 t) =
      (√2)⁻¹ • D (0, (1 : ℂ) * SolidTorus.turn 0 t)
    rw [← map_smul]
    congr 1
    refine Prod.ext (by simp) ?_
    show _ = (√2)⁻¹ • ((1 : ℂ) * SolidTorus.turn 0 t)
    rw [one_mul, Complex.real_smul]
  have hp : SolidTorus.tube b.proj = b.proj := congrArg Bundle.TotalSpace.proj h1
  rw [tangentMap_comp_at _ (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp))
    (SolidTorus.contMDiff_tube.mdifferentiableAt (by simp)), h1]
  refine Bundle.TotalSpace.ext hp (heq_of_eq ?_)
  show mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.tube b.proj
    ((√2)⁻¹ • b.2) = ((√2)⁻¹ * (√2)⁻¹) • b.2
  have h2 : mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) SolidTorus.tube b.proj b.2 =
      (√2)⁻¹ • b.2 := congrArg (fun v => modelVec (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) v.2) h1
  rw [map_smul, h2]
  exact smul_smul _ _ _

variable {F : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))} {c : Fin F.numComponents}
  {W U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {τ : Circle × ℂ → W}
  (hτ : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ τ) (hi : Injective τ)
  (ho : IsOrientationPreserving SolidTorus.orientation ((standardOrientation 3).restrict W) τ)
  (hc : ∀ t, F.band c t = tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → (EuclideanSpace ℝ (Fin 3)))
    (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ ((coreLink 0).band (0 : Fin 1) t)))
  (hW : ∀ j, j ≠ c → ∀ t, F.curve j t ∉ W) (hU : Disjoint (U : Set _) F.image)
  (j : coreComplement τ → U) (hjv : ∀ x, (j x).1 = ((x : W) : EuclideanSpace ℝ (Fin 3)))
  (hjs : ContMDiff (𝓡 3) (𝓡 3) ∞ j) (hji : Injective j)
  (hjo : IsOrientationPreserving (((standardOrientation 3).restrict W).restrict (coreComplement τ))
    ((standardOrientation 3).restrict U) j)
include hc hW hjv

/-- Beside the link the bracket of a skein of the torus next to a component is a linear form on
the solid torus at the product of the colour of the component with that skein. -/
theorem exists_shellForm (P : Fin F.numComponents → Polynomial ℂ)
    (x : SkeinModule (((standardOrientation 3).restrict W).restrict (coreComplement τ)) ℂ A) :
    ∃ Λ : SkeinModule SolidTorus.orientation ℂ A →ₗ[ℂ] ℂ, ∀ (Q : Polynomial ℂ)
      (y : SkeinAlgebra Skein.Torus.orientation ℂ A),
      spaceBracket A (spectatorMap (standardOrientation 3) A hU (update P c Q)
          (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A y x))) =
        Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q * y)) := by
  classical
  let κ := Fintype.equivFin {i : Fin F.numComponents // i ≠ c}
  let F' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) := ⟨_, fun i => F.band (κ.symm i),
    ⟨fun i => F.isFramedLinkBand.smooth _, fun i => F.isFramedLinkBand.periodic _,
      fun i i' s t h => ⟨κ.symm.injective (Subtype.ext (F.isFramedLinkBand.injective _ _ s t h).1),
        (F.isFramedLinkBand.injective _ _ s t h).2⟩,
      fun i => F.isFramedLinkBand.independent _⟩⟩
  have hW' : Disjoint (W : Set _) F'.image := disjoint_right.2 fun p hp => by
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hp
    exact hW _ (κ.symm i).2 t
  have hK : Disjoint ((coreComplement τ : TopologicalSpace.Opens W) : Set W)
      (innerCore hτ hi ho).image := disjoint_right.2 fun p hp => by
    rw [FramedLink.image_map] at hp
    obtain ⟨q, hq, rfl⟩ := hp
    obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hq
    obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
    intro hmem
    refine (SolidTorus.mem_coreComplement hτ.continuous).1 hmem
      ⟨((coreLink 0).band (0 : Fin 1) t).proj.1, congrArg τ ?_⟩
    refine Eq.trans ?_ (congrArg Bundle.TotalSpace.proj (tangentMap_tube_tube_coreLink t)).symm
    refine Prod.ext rfl ?_
    show (0 : ℂ) = ((0 : ℝ) : ℂ) * SolidTorus.turn 0 t
    simp
  let P' : Fin F'.numComponents → Polynomial ℂ := fun i => P (κ.symm i)
  refine ⟨(spaceBracket A).comp ((spectatorMap (standardOrientation 3) A hW' P').comp
    ((SkeinModule.union₂ ℂ A (hτ.comp SolidTorus.contMDiff_tube) (hi.comp SolidTorus.tube_injective)
      (KnotPolynomial.isOrientationPreserving_comp_tube hτ ho) contMDiff_subtype_val
      Subtype.val_injective
      (((standardOrientation 3).restrict W).isOrientationPreserving_restrict
        (SolidTorus.outside (τ ∘ SolidTorus.tube)))
      (SolidTorus.disjoint_range_outside (τ ∘ SolidTorus.tube))).flip
      (SkeinModule.map ℂ A (SolidTorus.contMDiff_pushOutside hτ hi ho)
        (SolidTorus.pushOutside_injective hτ hi)
        (SolidTorus.isOrientationPreserving_pushOutside hτ hi ho) x))), fun Q y => ?_⟩
  simp only [LinearMap.comp_apply, LinearMap.flip_apply]
  rw [← SolidTorus.spectatorMap_coreUnion hτ hi ho hK Q y x]
  refine congrArg (spaceBracket A) ?_
  suffices h : (spectatorMap (standardOrientation 3) A hU (update P c Q)).comp
      (SkeinModule.map ℂ A hjs hji hjo) =
        (spectatorMap (standardOrientation 3) A hW' P').comp
          (spectatorMap ((standardOrientation 3).restrict W) A hK fun _ => Q) from
    LinearMap.congr_fun h _
  refine SkeinModule.hom_ext fun L => ?_
  have hWi := ((standardOrientation 3).isOrientationPreserving_restrict W).injective_mfderiv
  have hCi := (((standardOrientation 3).restrict W).isOrientationPreserving_restrict
    (coreComplement τ)).injective_mfderiv
  rw [LinearMap.comp_apply, LinearMap.comp_apply, SkeinModule.map_mk, spectatorMap_mk,
    spectatorMap_mk, spectatorSkein, spectatorSkein]
  refine Eq.trans ?_ (spectatorMap_threadEach hW' P' _ _).symm
  set L₁ := (L.map hjs hji hjo.injective_mfderiv).map (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective
    ((standardOrientation 3).isOrientationPreserving_restrict U).injective_mfderiv
  set L₂ := L.map (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hCi
  -- shorten the framing of the component
  obtain ⟨J, e₀, hJc, hJ, hthread⟩ := threadEach_scale
    (o := standardOrientation 3) (A := A) (L₁.union F (disjoint_image_val hU _))
    (Fin.natAdd L₁.numComponents c) (a := (√2)⁻¹ * (√2)⁻¹) (by positivity)
    (Fin.append (fun _ => X) (update P c Q))
  rw [← hthread]
  let σ : Fin ((L.numComponents + 1) + F'.numComponents) →
      Fin (L.numComponents + F.numComponents) :=
    Fin.addCases (Fin.addCases (Fin.castAdd F.numComponents) fun _ => Fin.natAdd L.numComponents c)
      fun i => Fin.natAdd L.numComponents (κ.symm i : Fin F.numComponents)
  have hσ : Bijective σ := by
    refine ⟨fun a b hab => ?_, fun i => ?_⟩
    · have hl : ∀ (p : Fin L.numComponents) (q : Fin F.numComponents),
          Fin.castAdd F.numComponents p ≠ Fin.natAdd L.numComponents q := fun p q h => by
        have := congrArg Fin.val h
        simp at this
        omega
      induction a using Fin.addCases with
      | left a => induction b using Fin.addCases with
        | left b =>
          induction a using Fin.addCases with
          | left a => induction b using Fin.addCases with
            | left b => simpa [σ] using hab
            | right b => simp [σ, hl] at hab
          | right a => induction b using Fin.addCases with
            | left b => simp [σ, (hl _ _).symm] at hab
            | right b => rw [Subsingleton.elim a b]
        | right b =>
          induction a using Fin.addCases with
          | left a => simp [σ, hl] at hab
          | right a =>
            simp only [σ, Fin.addCases_left, Fin.addCases_right, Fin.natAdd_inj] at hab
            exact absurd hab.symm (κ.symm b).2
      | right a => induction b using Fin.addCases with
        | left b =>
          induction b using Fin.addCases with
          | left b => simp [σ, (hl _ _).symm] at hab
          | right b =>
            simp only [σ, Fin.addCases_left, Fin.addCases_right, Fin.natAdd_inj] at hab
            exact absurd hab (κ.symm a).2
        | right b =>
          simp only [σ, Fin.addCases_right, Fin.natAdd_inj] at hab
          rw [κ.symm.injective (Subtype.ext hab)]
    · induction i using Fin.addCases with
      | left i => exact ⟨Fin.castAdd _ (Fin.castAdd _ i), by simp [σ]⟩
      | right i =>
        by_cases h : i = c
        · exact ⟨Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1)), by simp [σ, h]⟩
        · exact ⟨Fin.natAdd _ (κ ⟨i, h⟩), by simp [σ]⟩
  refine Eq.trans ?_ (SkeinModule.threadEach_of_band_eq (o := standardOrientation 3) (A := A)
    (K := ((L₂.union (innerCore hτ hi ho) (disjoint_image_val hK L)).map
      (contMDiff_subtype_val (n := ∞)) Subtype.val_injective hWi).union F'
      (disjoint_image_val hW' _))
    (K' := J) ((Equiv.ofBijective σ hσ).trans e₀) (fun _ => false) (fun i t => ?_) _)
  · refine congrArg (SkeinModule.threadEach (standardOrientation 3) A J) (funext fun i => ?_)
    obtain ⟨i, rfl⟩ := e₀.surjective i
    obtain ⟨i, rfl⟩ := (Equiv.ofBijective σ hσ).surjective i
    refine Eq.trans (congrArg (Fin.append _ _) (Equiv.symm_apply_apply e₀ _)) (Eq.trans ?_
      (congrArg (Fin.append _ _)
        (Equiv.symm_apply_apply ((Equiv.ofBijective σ hσ).trans e₀) i).symm))
    show Fin.append (fun _ : Fin L.numComponents => X) (update P c Q) (σ i) =
      Fin.append (Fin.append (fun _ : Fin L.numComponents => X) fun _ : Fin 1 => Q) P' i
    induction i using Fin.addCases with
    | left i => induction i using Fin.addCases with
      | left i => simp [σ]
      | right i => simp [σ]
    | right i => simp [σ, P', update_of_ne (κ.symm i).2]
  · revert i
    show ∀ i : Fin (L.numComponents + 1 + F'.numComponents), J.band (e₀ (σ i)) t =
      Fin.append (α := ℝ → TangentBundle (𝓡 3) _) (m := L.numComponents + 1)
        (fun k s => tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → (EuclideanSpace ℝ (Fin 3)))
          (Fin.append (α := ℝ → TangentBundle (𝓡 3) W) (m := L.numComponents) (n := 1)
            L₂.band (innerCore hτ hi ho).band k s))
        F'.band i t
    intro i
    induction i using Fin.addCases with
    | left i =>
      refine Eq.trans ?_ (congrFun (Fin.append_left (α := ℝ → TangentBundle (𝓡 3) _)
        (m := L.numComponents + 1) _ F'.band i) t).symm
      induction i using Fin.addCases with
      | left i =>
        have hne : Fin.castAdd F.numComponents i ≠ Fin.natAdd L.numComponents c := fun h => by
          have := congrArg Fin.val h
          simp at this
          omega
        rw [show σ (Fin.castAdd _ (Fin.castAdd _ i)) = Fin.castAdd _ i by simp [σ], hJ _ hne]
        refine (congrFun (Fin.append_left L₁.band F.band i) t).trans ?_
        refine Eq.trans ?_ (congrArg (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → _))
          (congrFun (Fin.append_left L₂.band (innerCore hτ hi ho).band i) t)).symm
        show tangentMap (𝓡 3) (𝓡 3) (Subtype.val : U → _) (tangentMap (𝓡 3) (𝓡 3) j (L.band i t)) =
          tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → (EuclideanSpace ℝ (Fin 3)))
            (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : coreComplement τ → W) (L.band i t))
        rw [← tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
            (hjs.mdifferentiableAt (by simp)),
          ← tangentMap_comp_at _ (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))
            (contMDiff_subtype_val.mdifferentiableAt (n := ∞) (by simp))]
        exact congrArg (fun f => tangentMap (𝓡 3) (𝓡 3) f (L.band i t)) (_root_.funext hjv)
      | right i =>
        obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
        rw [show σ (Fin.castAdd _ (Fin.natAdd _ (0 : Fin 1))) = Fin.natAdd L.numComponents c by
          simp [σ]]
        refine (hJc t).trans ?_
        refine Eq.trans ?_ (congrArg (tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → _))
          (congrFun (Fin.append_right L₂.band (innerCore hτ hi ho).band (0 : Fin 1)) t)).symm
        have hb : (L₁.union F (disjoint_image_val hU _)).band (Fin.natAdd L₁.numComponents c) t =
            F.band c t := congrFun (Fin.append_right L₁.band F.band c) t
        rw [hb, hc]
        have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : W → _) := contMDiff_subtype_val
        show _ = tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → (EuclideanSpace ℝ (Fin 3)))
          (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) (τ ∘ (SolidTorus.tube ∘ SolidTorus.tube))
            ((coreLink 0).band (0 : Fin 1) t))
        rw [tangentMap_comp_at _ (hτ.mdifferentiableAt (by simp))
            ((SolidTorus.contMDiff_tube.comp SolidTorus.contMDiff_tube).mdifferentiableAt
              (by simp)),
          tangentMap_tube_tube_coreLink]
        refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
        show ((√2)⁻¹ * (√2)⁻¹) • (mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → _) _
            (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ _ _)) =
          mfderiv (𝓡 3) (𝓡 3) (Subtype.val : W → (EuclideanSpace ℝ (Fin 3))) _
            (mfderiv ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) τ _ (((√2)⁻¹ * (√2)⁻¹) • _))
        rw [map_smul, map_smul]
    | right i =>
      refine Eq.trans ?_ (congrFun (Fin.append_right (α := ℝ → TangentBundle (𝓡 3) _)
        (m := L.numComponents + 1) _ F'.band i) t).symm
      have hne : Fin.natAdd L.numComponents (κ.symm i : Fin F.numComponents) ≠
          Fin.natAdd L₁.numComponents c := fun h => (κ.symm i).2 ((Fin.natAdd_inj _).1 h)
      rw [show σ (Fin.natAdd _ i) = Fin.natAdd L.numComponents (κ.symm i : Fin F.numComponents) by
        simp [σ], hJ _ hne]
      exact congrFun (Fin.append_right L₁.band F.band (κ.symm i : Fin F.numComponents)) t

omit hc hW hjv

variable {M : ℕ}

/-- Changing the colour of a component of the link beside a skein is updating the colours. -/
lemma append_update_natAdd {n : ℕ} (P : Fin F.numComponents → Polynomial ℂ) (Q : Polynomial ℂ) :
    Fin.append (fun _ : Fin n => (X : Polynomial ℂ)) (update P c Q) =
      update (Fin.append (fun _ : Fin n => (X : Polynomial ℂ)) P) (Fin.natAdd n c) Q := by
  funext i
  induction i using Fin.addCases with
  | left i =>
    rw [Fin.append_left, update_of_ne, Fin.append_left]
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  | right i =>
    rcases eq_or_ne i c with rfl | hi
    · simp
    · rw [Fin.append_right, update_of_ne hi, update_of_ne (by simpa using hi), Fin.append_right]

/-- The difference of `A²` and `A⁻²` is regular. -/
lemma sq_sub_sq_inv_regular (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) (hM : 1 ≤ M) (x : ℂ)
    (hx : (((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ)) * x = 0) : x = 0 := by
  obtain ⟨h4, -⟩ := pow_facts_of_isPrimitiveRoot ⟨M, rfl⟩ hA
  refine (mul_eq_zero.1 hx).resolve_left fun h => h4.ne_one (by omega) ?_
  have hne := A.ne_zero
  simp [zpow_neg, sub_eq_zero] at h
  field_simp at h
  linear_combination h

/-- The bracket beside a link is killed by the colour `2 M` as a factor on a component. -/
theorem spaceBracket_spectatorMap_colour_mul
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) (hM : 1 ≤ M)
    (P : Fin F.numComponents → Polynomial ℂ) (Q : Polynomial ℂ)
    (v : SkeinModule ((standardOrientation 3).restrict U) ℂ A) :
    spaceBracket A (spectatorMap (standardOrientation 3) A hU
      (update P c (Polynomial.Chebyshev.S ℂ (2 * (M : ℤ)) * Q)) v) = 0 := by
  suffices h : (spaceBracket A).comp (spectatorMap (standardOrientation 3) A hU
      (update P c (Polynomial.Chebyshev.S ℂ (2 * (M : ℤ)) * Q))) = 0 from LinearMap.congr_fun h v
  refine SkeinModule.hom_ext fun L => ?_
  obtain ⟨-, h4N, -, -⟩ := pow_facts_of_isPrimitiveRoot ⟨M, rfl⟩ hA
  have hn : (2 * (M : ℤ)) = ((2 * M + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
  rw [LinearMap.comp_apply, spectatorMap_mk, spectatorSkein, append_update_natAdd, hn,
    LinearMap.zero_apply]
  exact SpaceBracket.spaceBracket_threadEach_colour_mul_eq_zero
    (sq_sub_sq_inv_regular hA hM) (r := 2 * M + 1) (by omega)
    (Units.ext (by simpa using h4N)) (fun x hx => (mul_eq_zero.1 hx).resolve_left
      (Nat.cast_ne_zero.2 (by omega))) ((L.map (contMDiff_subtype_val (n := ∞))
        Subtype.val_injective ((standardOrientation 3).isOrientationPreserving_restrict
          U).injective_mfderiv).union F (disjoint_image_val hU L)) (Fin.natAdd _ c)
    (Fin.append (fun _ => X) P) Q

/-- The factor `T_(2 M + 1)` on a component beside a skein is the factor `-2`. -/
theorem spectatorMap_chebyshev_mul (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
    (P : Fin F.numComponents → Polynomial ℂ) (Q : Polynomial ℂ) :
    spectatorMap (standardOrientation 3) A hU
        (update P c (Polynomial.Chebyshev.C ℂ (2 * (M : ℤ) + 1) * Q)) =
      (-2 : ℂ) • spectatorMap (standardOrientation 3) A hU (update P c Q) := by
  refine SkeinModule.hom_ext fun L => ?_
  rw [LinearMap.smul_apply, spectatorMap_mk, spectatorMap_mk, spectatorSkein, spectatorSkein,
    append_update_natAdd, append_update_natAdd]
  rw [show (2 * (M : ℤ) + 1) = ((2 * M + 1 : ℕ) : ℤ) by push_cast; ring]
  exact threadEach_chebyshev_mul_space ⟨M, rfl⟩ hA ((L.map (contMDiff_subtype_val (n := ∞))
    Subtype.val_injective ((standardOrientation 3).isOrientationPreserving_restrict
      U).injective_mfderiv).union F (disjoint_image_val hU L)) (Fin.natAdd _ c)
    (Fin.append (fun _ => X) P) Q

/-- A linear form on the solid torus that kills the factor `S_(2 M)` of the colour of the core and
takes the factor `T_(2 M + 1)` for `-2` satisfies at the even Kirby colour the relations of the
filling along the longitude. -/
theorem shellMap_evenKirbyColour_relations (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1)))
    (hM : 1 ≤ M) (Λ : SkeinModule SolidTorus.orientation ℂ A →ₗ[ℂ] ℂ)
    (hS : ∀ Q, Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0))
      (Polynomial.Chebyshev.S ℂ (2 * (M : ℤ)) * Q))) = 0)
    (hC : ∀ Q, Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0))
      (Polynomial.Chebyshev.C ℂ (2 * (M : ℤ) + 1) * Q))) =
        -2 * Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q))) :
    let Ω := aeval (shearedCurve A 0 (1, 0)) (ProductToSum.evenKirbyColour A M)
    Λ (LensSpace.shellMap ℂ A (Ω * Torus.threaded A 1 0)) =
        (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * Λ (LensSpace.shellMap ℂ A Ω) ∧
      Λ (LensSpace.shellMap ℂ A (Ω * Torus.threaded A 1 (-1))) =
        -(A : ℂ) ^ 3 * Λ (LensSpace.shellMap ℂ A (Ω * Torus.threaded A 0 1)) := by
  obtain ⟨-, -, h2N, -⟩ := pow_facts_of_isPrimitiveRoot ⟨M, rfl⟩ hA
  have hA' : A ^ (2 * (2 * M + 1)) = 1 := Units.ext (by simpa using h2N)
  have hreg := sq_sub_sq_inv_regular hA hM
  have h := SolidTorus.filling_shellMap (R := ℂ) (A := A) 0
  have hl := ProductToSum.Filling.apply_colour_reflect (f := LensSpace.shellMap ℂ A)
    (T := shearedCurve A 0) Λ (M := M) (fun z hz => (mul_eq_zero.1 hz).resolve_left two_ne_zero)
    hS hC
  refine ⟨?_, ?_⟩
  · refine Eq.trans ?_ ((h.evenKirbyColour_longitude Λ hreg hA' hl).trans ?_)
    · simp [shearedCurve]
    · simp [zpow_neg, sq]
  · refine Eq.trans ?_ ((h.evenKirbyColour_turned Λ hreg hA' hl).trans ?_)
    · simp [shearedCurve]
    · simp [shearedCurve, zpow_ofNat]

include hc hW hjv

/-- At a component threaded with the Kirby colour, beside the others, the bracket of a skein of
the torus next to the component satisfies the two relations of its filling. -/
theorem kirbyFunctional_relations (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) (hM : 1 ≤ M)
    (x : SkeinModule (((standardOrientation 3).restrict W).restrict (coreComplement τ)) ℂ A) :
    kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo
        (coreUnion hτ hi ho ℂ A (Torus.threaded A 1 0) x)) =
      (-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo x) ∧
    kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo
        (coreUnion hτ hi ho ℂ A (Torus.threaded A 1 (-1)) x)) =
      -(A : ℂ) ^ 3 * kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo
        (coreUnion hτ hi ho ℂ A (Torus.threaded A 0 1) x)) := by
  set Ω := ProductToSum.evenKirbyColour A M
  obtain ⟨Λ, hΛ⟩ := exists_shellForm hτ hi ho hc hW hU j hjv hjs hji hjo (fun _ => Ω) x
  have hu : update (fun _ : Fin F.numComponents => Ω) c Ω = fun _ => Ω :=
    update_eq_self c fun _ => Ω
  have hG : ∀ y, kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo
      (coreUnion hτ hi ho ℂ A y x)) =
        Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω * y)) := fun y => by
    exact (congrArg (fun P => spaceBracket A (spectatorMap (standardOrientation 3) A hU P
      (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A y x)))) hu.symm).trans (hΛ Ω y)
  have hone : coreUnion hτ hi ho ℂ A 1 x = x :=
    LinearMap.congr_fun (Skein.coreUnion_one (A := A) hτ hi ho) x
  have h1 : kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo x) =
      Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Ω)) :=
    ((congrArg (fun z => kirbyFunctional A M hU (SkeinModule.map ℂ A hjs hji hjo z))
      hone.symm).trans (hG 1)).trans (congrArg (fun z => Λ (LensSpace.shellMap ℂ A z)) (mul_one _))
  have hone' : ∀ Q, Λ (LensSpace.shellMap ℂ A (aeval (shearedCurve A 0 (1, 0)) Q)) =
      spaceBracket A (spectatorMap (standardOrientation 3) A hU (update (fun _ => Ω) c Q)
        (SkeinModule.map ℂ A hjs hji hjo (coreUnion hτ hi ho ℂ A 1 x))) := fun Q =>
    ((hΛ Q 1).trans (congrArg (fun z => Λ (LensSpace.shellMap ℂ A z)) (mul_one _))).symm
  obtain ⟨r1, r2⟩ := shellMap_evenKirbyColour_relations hA hM Λ
    (fun Q => (hone' _).trans (spaceBracket_spectatorMap_colour_mul hU hA hM (fun _ => Ω) Q _))
    (fun Q => (hone' _).trans ((congrArg (spaceBracket A) (LinearMap.congr_fun
      (spectatorMap_chebyshev_mul hU hA (fun _ => Ω) Q) _)).trans
        (((congrArg (spaceBracket A) (LinearMap.smul_apply _ _ _)).trans
          ((spaceBracket A).map_smul (-2 : ℂ) _)).trans (congrArg (-2 * ·) (hone' Q).symm))))
  refine ⟨?_, ?_⟩
  · exact (hG _).trans (r1.trans (congrArg ((-(A : ℂ) ^ 2 - (A : ℂ)⁻¹ ^ 2) * ·) h1.symm))
  · exact (hG _).trans (r2.trans (congrArg (-(A : ℂ) ^ 3 * ·) (hG _).symm))

omit hc hW hjv

/-- The meridian has different values at the colour `0` and at the other colours below `2 M`
that are even. -/
lemma meridian_eigenvalue_ne (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) {i : ℕ}
    (hi0 : 0 < i) (hiM : i < M) :
    -((A ^ (2 * (2 * (i : ℤ)) + 2) : ℂˣ) : ℂ) - ((A ^ (-(2 * (2 * (i : ℤ)) + 2)) : ℂˣ) : ℂ) ≠
      -((A ^ (2 : ℤ) : ℂˣ) : ℂ) - ((A ^ (-2 : ℤ) : ℂˣ) : ℂ) := by
  obtain ⟨h4, -⟩ := pow_facts_of_isPrimitiveRoot ⟨M, rfl⟩ hA
  intro h
  have hne := A.ne_zero
  have h' : (((A : ℂ) ^ 4) ^ i - 1) * (((A : ℂ) ^ 4) ^ (i + 1) - 1) = 0 := by
    have e : ∀ k : ℕ, ((A ^ (k : ℤ) : ℂˣ) : ℂ) = (A : ℂ) ^ k := fun k => by simp
    rw [zpow_neg, zpow_neg, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val,
      show (2 * (2 * (i : ℤ)) + 2) = ((4 * i + 2 : ℕ) : ℤ) by push_cast; ring,
      show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, e, e] at h
    field_simp at h
    refine mul_left_cancel₀ (pow_ne_zero 2 hne) ?_
    rw [← pow_mul, ← pow_mul, show 4 * (i + 1) = 4 * i + 4 by ring, mul_zero]
    linear_combination (-1 : ℂ) * h
  rcases mul_eq_zero.1 h' with e | e
  · exact h4.pow_ne_one_of_pos_of_lt hi0.ne' (by omega) (sub_eq_zero.1 e)
  · exact h4.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.1 e)

include hτ hi ho hc hW hjv hjs hji hjo

/-- If the bracket beside the link with the colour `1` at a component is not zero, it stays so
when that colour becomes the Kirby colour. -/
theorem exists_spectatorMap_evenKirbyColour_ne_zero
    (hA : IsPrimitiveRoot (A : ℂ) (2 * (2 * M + 1))) (hM : 1 ≤ M) (hs : Surjective j)
    (P : Fin F.numComponents → Polynomial ℂ) (hP : P c = 1)
    {v : SkeinModule ((standardOrientation 3).restrict U) ℂ A}
    (hv : spaceBracket A (spectatorMap (standardOrientation 3) A hU P v) ≠ 0) :
    ∃ v', spaceBracket A (spectatorMap (standardOrientation 3) A hU
      (update P c (ProductToSum.evenKirbyColour A M)) v') ≠ 0 := by
  obtain ⟨x, rfl⟩ := (SkeinModule.bijective_map_of_surjective hjs hji hjo hs).2 v
  obtain ⟨Λ, hΛ⟩ := exists_shellForm hτ hi ho hc hW hU j hjv hjs hji hjo P x
  let l : ℕ → ℂ := fun i => -((A ^ (2 * (2 * (i : ℤ)) + 2) : ℂˣ) : ℂ) -
    ((A ^ (-(2 * (2 * (i : ℤ)) + 2)) : ℂˣ) : ℂ)
  let p : Polynomial ℂ := ∏ i ∈ Finset.Ico 1 M, (X - Polynomial.C (l i))
  have hz : ∀ i < M, i ≠ 0 → p.eval (l i) = 0 := fun i hi hi0 => by
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (i := i) (Finset.mem_Ico.2 ⟨Nat.one_le_iff_ne_zero.2 hi0, hi⟩)
      (by simp)
  refine ⟨SkeinModule.map ℂ A hjs hji hjo
    (coreUnion hτ hi ho ℂ A (aeval (shearedCurve A 0 (0, 1)) p) x), ?_⟩
  rw [hΛ, ProductToSum.evenKirbyColour, map_sum, Finset.sum_mul, map_sum, map_sum,
    Finset.sum_eq_single 0]
  · rw [← Polynomial.smul_eq_C_mul, map_smul, smul_mul_assoc, map_smul, map_smul,
      SolidTorus.shellMap_colour_mul_aeval, map_smul, smul_eq_mul, smul_eq_mul]
    refine mul_ne_zero ?_ (mul_ne_zero ?_ ?_)
    · simp [ProductToSum.circleWeight]
    · rw [Polynomial.eval_prod, Finset.prod_ne_zero_iff]
      intro i hi
      obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.1 hi
      simpa [sub_ne_zero, l] using (meridian_eigenvalue_ne hA hi1 hi2).symm
    · have e := hΛ 1 1
      rw [mul_one] at e
      rw [show (2 * ((0 : ℕ) : ℤ)) = 0 by simp, Polynomial.Chebyshev.S_zero, ← e, ← hP,
        update_eq_self, LinearMap.congr_fun (Skein.coreUnion_one (A := A) hτ hi ho) x]
      exact hv
  · intro i hi hi0
    rw [← Polynomial.smul_eq_C_mul, map_smul, smul_mul_assoc, map_smul, map_smul,
      SolidTorus.shellMap_colour_mul_aeval, map_smul,
      show Polynomial.eval _ p = 0 from hz i (Finset.mem_range.1 hi) hi0, zero_smul, smul_zero]
  · intro h
    exact absurd (Finset.mem_range.2 hM) h

end Canon.Skein

end
