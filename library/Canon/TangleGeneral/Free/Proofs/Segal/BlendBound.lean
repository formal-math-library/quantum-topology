import Canon.CobordismLow.Structured.Proofs.Continuous.Transport
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.BlendDerivative

/-!
# Bounds for blending nearby members without heights

A blend along a retraction which keeps one time carries a member over a parameter towards the one
over a nearby parameter.  Over a compact set of times all that this needs holds for parameters
closer than some bound: the points lie in the domain, the points over a smaller set of times come
from the interior, the tangent spaces still surject onto the later times over given intervals, the
derivative of the retraction carried along stays injective on the tangent spaces at an intermediate
parameter, and every point over the second parameter comes from the first.

## Main definitions

* `TangleGeneral.Segal.IsBlendRoom`: these conditions.
* `TangleGeneral.Segal.roomTest`: a map injective where the derivative carried along is.

## Main results

* `TangleGeneral.Segal.fibreDeriv_retraction`: the derivative of a retraction is a projection onto
  the tangent space.
* `TangleGeneral.Segal.exists_blendRoom`: the bound.
-/

open Set Filter Canon.Bordism
open scoped Topology ContDiff

noncomputable section

namespace TangleGeneral.Segal

section Retraction

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*} [MetricSpace P]
  {S : Set (E × P)} {τ : E →L[ℝ] ℝ} {U : Set (E × P)} {r : E × P → E}

/-- The derivative of a retraction at a point of the submanifold is a projection onto the tangent
space which keeps the form. -/
theorem fibreDeriv_retraction (hr : IsRetractionPreserving S τ U r) {x : E × P} (hx : x ∈ U)
    (hxS : x ∈ S) :
    IsIdempotentElem (fibreDeriv r x) ∧
      LinearMap.range (fibreDeriv r x).toLinearMap =
        Submodule.span ℝ (tangentConeAt ℝ {e | (e, x.2) ∈ S} x.1) ∧
      ∀ v, τ (fibreDeriv r x v) = τ v := by
  obtain ⟨hU, hrs, hrS, hrid⟩ := hr
  set D := fibreDeriv r x
  set A : Set E := {e | (e, x.2) ∈ S}
  set W := Submodule.span ℝ (tangentConeAt ℝ A x.1)
  have hd : HasFDerivAt (fun e ↦ r (e, x.2)) D x.1 := hrs.hasFDerivAt hx
  have hV : {e : E | (e, x.2) ∈ U} ∈ 𝓝 x.1 :=
    (hU.preimage (Continuous.prodMk_left x.2)).mem_nhds hx
  have hmem : ∀ v, D v ∈ W := fun v ↦ by
    have h := (hd.hasFDerivWithinAt (s := {e : E | (e, x.2) ∈ U})).mapsTo_tangent_cone
      (show v ∈ tangentConeAt ℝ _ x.1 by rw [tangentConeAt_of_mem_nhds hV]; trivial)
    rw [show r (x.1, x.2) = x.1 from hrid x hx hxS] at h
    refine Submodule.subset_span (tangentConeAt_mono ?_ h)
    rintro _ ⟨e, he, rfl⟩
    exact (hrS (e, x.2) he).1
  have hfix : EqOn D (ContinuousLinearMap.id ℝ E) W := by
    refine LinearMap.eqOn_span' (f := D.toLinearMap) (g := (ContinuousLinearMap.id ℝ E).toLinearMap)
      ?_
    rw [← tangentConeAt_inter_nhds hV]
    exact (hd.hasFDerivWithinAt).unique_on ((hasFDerivWithinAt_id x.1 _).congr
      (fun e he ↦ hrid (e, x.2) he.2 he.1) (hrid x hx hxS))
  refine ⟨ContinuousLinearMap.ext fun v ↦ hfix (hmem v), le_antisymm ?_ fun v hv ↦
    ⟨v, hfix hv⟩, fun v ↦ ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact hmem v
  · exact IsSmoothAlongFibres.fibreDeriv_section hU hrs τ (ι := τ) (fun y hy ↦ (hrS y hy).2) hx v

end Retraction

variable {n d : ℕ} {K₀ : Fin d → ℕ} {P : Type} [MetricSpace P]
  {S : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)} {τ : (Fin 0 → ℝ) × (Fin d → ℝ) →L[ℝ] ℝ}
  {U : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P)}
  {r : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P → (Fin 0 → ℝ) × (Fin d → ℝ)}
  {G : OpenPartialHomeomorph
    ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)) ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P))}

/-- What a blend of parameters closer than `δ` needs, over two sets of times and given
intervals. -/
structure IsBlendRoom (S : Set (((Fin 0 → ℝ) × (Fin d → ℝ)) × P))
    (r : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P → (Fin 0 → ℝ) × (Fin d → ℝ))
    (G : OpenPartialHomeomorph
      ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)) ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)))
    (C₁ C₂ : Set (Fin d → ℝ)) (lo hi : ∀ j, Fin (K₀ j + 1) → ℝ) (mid : C((P × P) × ℝ, P))
    (δ : ℝ) : Prop where
  mem_source : ∀ e a b, (e, a) ∈ S → e.2 ∈ C₁ → dist a b < δ →
    ∀ c ∈ Icc (0 : ℝ) 1, ((e, c), (a, b)) ∈ G.source
  mem_interior : ∀ e a b, (e, a) ∈ S → e.2 ∈ C₁ → dist a b < δ → ∀ c ∈ Icc (0 : ℝ) 1,
    (blendPoint r ((e, c), (a, b))).1.2 ∈ C₂ → e.2 ∈ interior C₁
  surjective : ∀ e a b, (e, a) ∈ S → e.2 ∈ C₁ → dist a b < δ → ∀ c ∈ Icc (0 : ℝ) 1, ∀ j t,
    (blendPoint r ((e, c), (a, b))).1.2 j ∈ Icc (lo j t) (hi j t) → ∀ w : Fin d → ℝ,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, a) ∈ S} e),
        ∀ j', j ≤ j' → (fibreDeriv (blendPoint r) ((e, c), (a, b)) (v, 0)).1.2 j' = w j'
  mem_mid : ∀ e a b, (e, a) ∈ S → e.2 ∈ C₁ → dist a b < δ → ∀ c ∈ Icc (0 : ℝ) 1,
    ((e, (1 : ℝ)), (a, mid ((a, b), c))) ∈ G.source
  injOn : ∀ e a b, (e, a) ∈ S → e.2 ∈ C₁ → dist a b < δ → ∀ c ∈ Icc (0 : ℝ) 1,
    InjOn (fun v ↦ fibreDeriv r (e, a)
        (fibreDeriv (fun y ↦ (G.symm y).1) (G ((e, c), (a, b))) (v, 0)).1)
      (Submodule.span ℝ (tangentConeAt ℝ {x | (x, mid ((a, b), c)) ∈ S}
        (r (e, mid ((a, b), c)))))
  exists_preimage : ∀ y a b, (y, b) ∈ S → y.2 ∈ C₂ → dist a b < δ →
    ∃ e, (e, a) ∈ S ∧ e.2 ∈ C₁ ∧ ((e, (1 : ℝ)), (a, b)) ∈ G.source ∧ r (e, b) = y

/-- Near a point every point over the second parameter comes from one over the first. -/
theorem eventually_exists_preimage (hG : IsBlending S τ U r G) (hS : IsFibrewiseSubmanifold n S)
    {p : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P} (hp : p ∈ S)
    (hx : ((p.1, (1 : ℝ)), (p.2, p.2)) ∈ G.source) {V : Set (Fin d → ℝ)} (hV : IsOpen V)
    (hpV : p.1.2 ∈ V) (c : ℝ) :
    ∀ᶠ q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P in 𝓝 (p, c, p.2), q.1 ∈ S →
      ∃ e, (e, q.2.2) ∈ S ∧ e.2 ∈ V ∧ ((e, (1 : ℝ)), (q.2.2, q.1.2)) ∈ G.source ∧
        r (e, q.1.2) = q.1.1 := by
  have hτ : ∀ x ∈ G.source, τ (blendPoint r x).1 = τ x.1.1 := fun x hx ↦ hG.tau_blendPoint hx
  set Θ := blendMap hG.apply_eq hτ (⟨Prod.fst, continuous_fst⟩ : C(P × P, P))
    ⟨Prod.snd, continuous_snd⟩ (ContinuousMap.const ℝ 1)
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_blendMap (hG := hG.apply_eq) (hτ := hτ)
    (α := (⟨Prod.fst, continuous_fst⟩ : C(P × P, P))) (β := ⟨Prod.snd, continuous_snd⟩)
    (χ := ContinuousMap.const ℝ 1) contDiff_const hG.smooth hG.smooth_symm
  have hSa := hS.preimage (f := (Prod.fst : P × P → P)) continuous_fst
  have hSb := hS.preimage (f := (Prod.snd : P × P → P)) continuous_snd
  have hval : ∀ z ∈ Prod.map id Prod.fst ⁻¹' S ∩ Θ.source,
      Θ z = (r (z.1, z.2.2), z.2) ∧ (r (z.1, z.2.2), z.2.2) ∈ S := by
    intro z hz
    obtain ⟨h, h'⟩ := hG.blendPoint_of_mem (a := z.2.1) (b := z.2.2) hz.2 hz.1
    refine ⟨?_, h'⟩
    change ((G ((z.1, (1 : ℝ)), (z.2.1, z.2.2))).1.1, z.2) = _
    rw [hG.apply_eq, h]
  have himg : Θ '' (Prod.map id Prod.fst ⁻¹' S ∩ Θ.source) ⊆ Prod.map id Prod.snd ⁻¹' S := by
    rintro _ ⟨z, hz, rfl⟩
    rw [(hval z hz).1]
    exact (hval z hz).2
  have hz₀ : ((p.1, (p.2, p.2)) : _ × _) ∈ Prod.map id Prod.fst ⁻¹' S ∩ Θ.source := ⟨hp, hx⟩
  have hΘ₀ : Θ (p.1, (p.2, p.2)) = (p.1, (p.2, p.2)) := by
    rw [(hval _ hz₀).1]
    exact Prod.ext (hG.retraction.2.2.2 _ (hG.mem_domain _ hx).1 hp) rfl
  have hev := hSb.eventually_mem_of_subset
    (hSa.image_inter_source Θ (fun _ _ ↦ rfl) hs hs') himg ⟨_, hz₀, hΘ₀⟩
  have htime : ∀ᶠ x in 𝓝 ((p.1, (p.2, p.2)) : _ × _), (Θ.symm x).1.2 ∈ V := by
    have hmem : ((p.1, (p.2, p.2)) : _ × _) ∈ Θ.target := hΘ₀ ▸ Θ.map_source hz₀.2
    refine ((continuous_snd.comp continuous_fst).continuousAt.comp
      (Θ.continuousAt_symm hmem)).eventually (hV.eventually_mem ?_)
    change (Θ.symm (p.1, (p.2, p.2))).1.2 ∈ V
    rw [← hΘ₀, Θ.left_inv hz₀.2]
    exact hpV
  have hcq : Continuous fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
      ((q.1.1, (q.2.2, q.1.2)) : _ × _) := by fun_prop
  filter_upwards [(hcq.continuousAt (x := (p, c, p.2))).eventually hev,
    (hcq.continuousAt (x := (p, c, p.2))).eventually htime] with q hq hqt hqS
  obtain ⟨z, hz, hzq⟩ := hq hqS
  rw [← hzq, Θ.left_inv hz.2] at hqt
  obtain ⟨e, a, b⟩ := z
  rw [(hval _ hz).1] at hzq
  simp only [Prod.mk.injEq] at hzq
  obtain ⟨hρ, rfl, rfl⟩ := hzq
  exact ⟨e, hz.1, hqt, hz.2, hρ⟩

/-- The test at nearby parameters for the derivative of the retraction, carried along, to be
injective on the tangent space at the intermediate parameter: the composite with the projection
there, paired with the complementary projection. -/
def roomTest (r : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P → (Fin 0 → ℝ) × (Fin d → ℝ))
    (G : OpenPartialHomeomorph
      ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)) ((((Fin 0 → ℝ) × (Fin d → ℝ)) × ℝ) × (P × P)))
    (mid : C((P × P) × ℝ, P)) (q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P) :
    ((Fin 0 → ℝ) × (Fin d → ℝ)) →L[ℝ]
      ((Fin 0 → ℝ) × (Fin d → ℝ)) × ((Fin 0 → ℝ) × (Fin d → ℝ)) :=
  let m := mid ((q.1.2, q.2.2), q.2.1)
  let Pm := fibreDeriv r (r (q.1.1, m), m)
  (((fibreDeriv r q.1).comp ((ContinuousLinearMap.fst ℝ _ ℝ).comp
    ((fibreDeriv (fun y ↦ (G.symm y).1) (G ((q.1.1, q.2.1), (q.1.2, q.2.2)))).comp
      (ContinuousLinearMap.inl ℝ _ ℝ)))).comp Pm).prod (1 - Pm)

variable {C₁ C₂ : Set (Fin d → ℝ)} {lo hi : ∀ j, Fin (K₀ j + 1) → ℝ} {mid : C((P × P) × ℝ, P)}
  {p : ((Fin 0 → ℝ) × (Fin d → ℝ)) × P} {c : ℝ}

/-- The blended times are continuous at the diagonal. -/
theorem continuousAt_blendTimes (hG : IsBlending S τ U r G)
    (hx : ((p.1, c), (p.2, p.2)) ∈ G.source) :
    ContinuousAt (fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
      (blendPoint r ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2) (p, c, p.2) :=
  (continuous_snd.comp continuous_fst).continuousAt.comp
    (ContinuousAt.comp (g := blendPoint r)
      (f := fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2))) (x := (p, c, p.2))
      (hG.smooth.continuousOn.continuousAt (G.open_source.mem_nhds hx)) (by fun_prop))

/-- Near the diagonal only interior points are blended into the smaller set of times. -/
theorem eventually_mem_interior (hG : IsBlending S τ U r G) (hC₂ : IsClosed C₂)
    (hC : C₂ ⊆ interior C₁) (hx : ((p.1, c), (p.2, p.2)) ∈ G.source) :
    ∀ᶠ q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P in 𝓝 (p, c, p.2),
      (blendPoint r ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 ∈ C₂ → q.1.1.2 ∈ interior C₁ := by
  by_cases h : p.1.2 ∈ interior C₁
  · exact ((show Continuous fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦ q.1.1.2 by
      fun_prop).continuousAt.eventually (isOpen_interior.eventually_mem h)).mono
        fun q hq _ ↦ hq
  · have h' : (blendPoint r ((p.1, c), (p.2, p.2))).1.2 ∉ C₂ := by
      rw [hG.blendPoint_of_eq (x := ((p.1, c), (p.2, p.2))) hx rfl]
      exact fun h' ↦ h (hC h')
    exact ((continuousAt_blendTimes hG hx).eventually
      (hC₂.isOpen_compl.eventually_mem h')).mono fun q hq hq' ↦ absurd hq' hq

/-- Near the diagonal the blended tangent spaces surject onto the later times over the given
intervals. -/
theorem eventually_surjective_times (hG : IsBlending S τ U r G) (hS : IsFibrewiseSubmanifold n S)
    (hp : p ∈ S) (hx : ((p.1, c), (p.2, p.2)) ∈ G.source)
    (hsub : ∀ j t, p.1.2 j ∈ Icc (lo j t) (hi j t) → ∀ w : Fin d → ℝ,
      ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, p.2) ∈ S} p.1),
        ∀ j', j ≤ j' → v.2 j' = w j') :
    ∀ᶠ q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P in 𝓝 (p, c, p.2), ∀ j t, q.1 ∈ S →
      (blendPoint r ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 j ∈ Icc (lo j t) (hi j t) →
      ∀ w : {j' // j ≤ j'} → ℝ, ∃ v ∈ Submodule.span ℝ
        (tangentConeAt ℝ {e | (e, q.1.2) ∈ S} q.1.1),
        (ContinuousLinearMap.pi fun j' : {j' // j ≤ j'} ↦
            (ContinuousLinearMap.proj j'.1).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _))
          (fibreDeriv (blendPoint r) ((q.1.1, q.2.1), (q.1.2, q.2.2)) (v, 0)).1 = w := by
  refine eventually_all.2 fun j ↦ eventually_all.2 fun t ↦ ?_
  by_cases ht : p.1.2 j ∈ Icc (lo j t) (hi j t)
  · refine (hG.eventually_surjective hS _ hp hx fun w ↦ ?_).mono fun q hq hqS _ ↦ hq hqS
    obtain ⟨v, hv, hvw⟩ := hsub j t ht fun j' ↦ if h : j ≤ j' then w ⟨j', h⟩ else 0
    exact ⟨v, hv, funext fun j' ↦ by simpa [j'.2] using hvw j'.1 j'.2⟩
  · have h' : (blendPoint r ((p.1, c), (p.2, p.2))).1.2 j ∉ Icc (lo j t) (hi j t) := by
      rw [hG.blendPoint_of_eq (x := ((p.1, c), (p.2, p.2))) hx rfl]
      exact ht
    exact (((continuous_apply j).continuousAt.comp (continuousAt_blendTimes hG hx)).eventually
      (isClosed_Icc.isOpen_compl.eventually_mem h')).mono fun q hq _ hq' ↦ absurd hq' hq

/-- The test is continuous at the diagonal and the point it reads stays in the domain of the
retraction. -/
theorem continuousAt_roomTest (hG : IsBlending S τ U r G) (hp : p ∈ S)
    (hx : ((p.1, c), (p.2, p.2)) ∈ G.source) (hm : mid ((p.2, p.2), c) = p.2) :
    ContinuousAt (roomTest r G mid) (p, c, p.2) ∧ ∀ᶠ q in 𝓝 (p, c, p.2),
      (r (q.1.1, mid ((q.1.2, q.2.2), q.2.1)), mid ((q.1.2, q.2.2), q.2.1)) ∈ U := by
  obtain ⟨hUo, hrs, -, hrid⟩ := hG.retraction
  have hpU : p ∈ U := (hG.mem_domain _ hx).1
  have hrU : (r (p.1, mid ((p.2, p.2), c)), mid ((p.2, p.2), c)) ∈ U := by
    rw [hm, hrid p hpU hp]
    exact hpU
  let cx := fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
    ((q.1.1, q.2.1), (q.1.2, q.2.2))
  let cm := fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦ mid ((q.1.2, q.2.2), q.2.1)
  have hcm : Continuous cm := mid.continuous.comp (by fun_prop)
  have c₁ : ContinuousAt (fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
      fibreDeriv r q.1) (p, c, p.2) :=
    ContinuousAt.comp (g := fibreDeriv r)
      ((hrs.fibreDeriv hUo).continuousOn.continuousAt (hUo.mem_nhds hpU))
      continuous_fst.continuousAt
  have c₂ : ContinuousAt (fun q ↦ fibreDeriv (fun y ↦ (G.symm y).1) (G (cx q))) (p, c, p.2) :=
    ContinuousAt.comp (g := fibreDeriv (fun y ↦ (G.symm y).1))
      ((hG.smooth_symm.fibreDeriv G.open_target).continuousOn.continuousAt
        (G.open_target.mem_nhds (G.map_source hx)))
      (ContinuousAt.comp (g := G) (f := cx) (x := (p, c, p.2)) (G.continuousAt hx)
        (by fun_prop))
  have c₃ : ContinuousAt (fun q ↦ (r (q.1.1, cm q), cm q)) (p, c, p.2) :=
    (ContinuousAt.comp (g := r) (x := (p, c, p.2))
      (f := fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦ (q.1.1, cm q))
      (hrs.continuousOn.continuousAt (hUo.mem_nhds (show (p.1, cm (p, c, p.2)) ∈ U by
        simpa [cm, hm] using hpU)))
      ((continuous_fst.comp continuous_fst).prodMk hcm).continuousAt).prodMk hcm.continuousAt
  have c₄ : ContinuousAt (fun q ↦ fibreDeriv r (r (q.1.1, cm q), cm q)) (p, c, p.2) :=
    ContinuousAt.comp (g := fibreDeriv r)
      ((hrs.fibreDeriv hUo).continuousOn.continuousAt (hUo.mem_nhds hrU)) c₃
  exact ⟨((ContinuousLinearMap.prodₗᵢ ℝ).continuous.continuousAt).comp
      (((c₁.clm_comp (continuousAt_const.clm_comp (c₂.clm_comp continuousAt_const))).clm_comp
        c₄).prodMk (continuousAt_const.sub c₄)),
    c₃.eventually (hUo.eventually_mem hrU)⟩

/-- At the diagonal the test is injective. -/
theorem injective_roomTest (hG : IsBlending S τ U r G) (hp : p ∈ S)
    (hx : ((p.1, c), (p.2, p.2)) ∈ G.source) (hm : mid ((p.2, p.2), c) = p.2) :
    Function.Injective (roomTest r G mid (p, c, p.2)) := by
  have hpU : p ∈ U := (hG.mem_domain _ hx).1
  have hrp : r (p.1, p.2) = p.1 := hG.retraction.2.2.2 p hpU hp
  refine (injective_iff_map_eq_zero _).2 fun v hv ↦ ?_
  have hD := (fibreDeriv_retraction hG.retraction hpU hp).1
  have hGd : fibreDeriv (fun y ↦ (G.symm y).1) (G ((p.1, c), (p.2, p.2)))
      (fibreDeriv r p v, 0) = (fibreDeriv r p v, 0) := by
    have h := hG.fibreDeriv_symm_apply hx (fibreDeriv r p v, 0)
    rwa [hG.fibreDeriv_of_eq hx rfl] at h
  have hv₁ := congrArg Prod.fst hv
  have hv₂ := congrArg Prod.snd hv
  simp only [roomTest, hm, hrp, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.inl_apply, ContinuousLinearMap.coe_fst', Prod.mk.eta, sub_apply,
    one_apply_eq_self, Prod.fst_zero, Prod.snd_zero] at hv₁ hv₂
  rw [hGd, show fibreDeriv r p (fibreDeriv r p v, (0 : ℝ)).1 =
    fibreDeriv r p v from DFunLike.congr_fun hD.eq v] at hv₁
  rw [hv₁, sub_zero] at hv₂
  exact hv₂

/-- Where the test is injective the derivative of the retraction carried along is injective on
the tangent space at the intermediate parameter. -/
theorem injOn_of_injective_roomTest (hG : IsBlending S τ U r G) {e : (Fin 0 → ℝ) × (Fin d → ℝ)}
    {a b : P} (he : (e, a) ∈ S) (hsrc : ((e, (1 : ℝ)), (a, mid ((a, b), c))) ∈ G.source)
    (hU : (r (e, mid ((a, b), c)), mid ((a, b), c)) ∈ U)
    (hinj : Function.Injective (roomTest r G mid ((e, a), c, b))) :
    InjOn (fun v ↦ fibreDeriv r (e, a)
        (fibreDeriv (fun y ↦ (G.symm y).1) (G ((e, c), (a, b))) (v, 0)).1)
      (Submodule.span ℝ (tangentConeAt ℝ {x | (x, mid ((a, b), c)) ∈ S}
        (r (e, mid ((a, b), c))))) := fun v hv v' hv' hvv ↦ by
  obtain ⟨hidem, hran, -⟩ :=
    fibreDeriv_retraction hG.retraction hU (hG.blendPoint_of_mem hsrc he).2
  obtain ⟨u, rfl⟩ := hran.ge hv
  obtain ⟨u', rfl⟩ := hran.ge hv'
  set D := fibreDeriv r (r (e, mid ((a, b), c)), mid ((a, b), c))
  have hD : ∀ x, D (D x) = D x := fun x ↦ DFunLike.congr_fun hidem.eq x
  refine hinj (Prod.ext ?_ ?_)
  · simpa [roomTest, D, hD] using hvv
  · simp [roomTest, D, hD]

/-- Points over the second parameter at the smaller set of times come from the first for
parameters closer than some bound. -/
theorem exists_pos_exists_preimage [CompactSpace P] (hG : IsBlending S τ U r G)
    (hS : IsFibrewiseSubmanifold n S) (hC₂ : IsClosed C₂) (hC : C₂ ⊆ interior C₁)
    (hK : IsCompact {q ∈ S | q.1.2 ∈ C₁})
    (hdiag : ∀ e a, (e, a) ∈ S → e.2 ∈ C₁ → ∀ c ∈ Icc (0 : ℝ) 1, ((e, c), (a, a)) ∈ G.source) :
    ∃ δ > 0, ∀ y a b, (y, b) ∈ S → y.2 ∈ C₂ → dist a b < δ →
      ∃ e, (e, a) ∈ S ∧ e.2 ∈ C₁ ∧ ((e, (1 : ℝ)), (a, b)) ∈ G.source ∧ r (e, b) = y := by
  have hsub : {q ∈ S | q.1.2 ∈ C₂} ⊆ {q ∈ S | q.1.2 ∈ C₁} :=
    fun q hq ↦ ⟨hq.1, interior_subset (hC hq.2)⟩
  have hK₂ : IsCompact {q ∈ S | q.1.2 ∈ C₂} := hK.of_isClosed_subset
    (by
      have h : {q ∈ S | q.1.2 ∈ C₂} = {q ∈ S | q.1.2 ∈ C₁} ∩ {q | q.1.2 ∈ C₂} :=
        Set.ext fun q ↦ ⟨fun h ↦ ⟨hsub h, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
      rw [h]
      exact hK.isClosed.inter (hC₂.preimage (continuous_snd.comp continuous_fst))) hsub
  obtain ⟨δ, hδ, h⟩ := exists_pos_forall_dist_lt hK₂ (Pr := fun q ↦ q.1 ∈ S →
    ∃ e, (e, q.2.2) ∈ S ∧ e.2 ∈ interior C₁ ∧ ((e, (1 : ℝ)), (q.2.2, q.1.2)) ∈ G.source ∧
      r (e, q.1.2) = q.1.1) <| by
    rintro p ⟨hp, hpt⟩ c -
    exact eventually_exists_preimage hG hS hp
      (hdiag p.1 p.2 hp (interior_subset (hC hpt)) 1 (right_mem_Icc.2 zero_le_one))
      isOpen_interior (hC hpt) c
  refine ⟨δ, hδ, fun y a b hy ht hd ↦ ?_⟩
  obtain ⟨e, he, het, hs, hr⟩ :=
    h (y, b) ⟨hy, ht⟩ 1 (right_mem_Icc.2 zero_le_one) a (by rwa [dist_comm]) hy
  exact ⟨e, he, interior_subset het, hs, hr⟩

/-- **Blends along a retraction have room for nearby parameters.** -/
theorem exists_blendRoom [CompactSpace P] (hG : IsBlending S τ U r G)
    (hS : IsFibrewiseSubmanifold n S) (hC₂ : IsClosed C₂)
    (hC : C₂ ⊆ interior C₁) (hK : IsCompact {q ∈ S | q.1.2 ∈ C₁})
    (hdiag : ∀ e a, (e, a) ∈ S → e.2 ∈ C₁ → ∀ c ∈ Icc (0 : ℝ) 1, ((e, c), (a, a)) ∈ G.source)
    (hsub : ∀ e a, (e, a) ∈ S → e.2 ∈ C₁ → ∀ j t, e.2 j ∈ Icc (lo j t) (hi j t) →
      ∀ w : Fin d → ℝ, ∃ v ∈ Submodule.span ℝ (tangentConeAt ℝ {x | (x, a) ∈ S} e),
        ∀ j', j ≤ j' → v.2 j' = w j')
    (mid : C((P × P) × ℝ, P)) (hmid : ∀ a c, mid ((a, a), c) = a) :
    ∃ δ > 0, IsBlendRoom S r G C₁ C₂ lo hi mid δ := by
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_dist_lt hK (Pr := fun q ↦ q.1 ∈ S →
    (((q.1.1, q.2.1), (q.1.2, q.2.2)) ∈ G.source ∧
      ((q.1.1, (1 : ℝ)), (q.1.2, mid ((q.1.2, q.2.2), q.2.1))) ∈ G.source) ∧
    ((blendPoint r ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 ∈ C₂ → q.1.1.2 ∈ interior C₁) ∧
    (∀ j t, (blendPoint r ((q.1.1, q.2.1), (q.1.2, q.2.2))).1.2 j ∈ Icc (lo j t) (hi j t) →
      ∀ w : {j' // j ≤ j'} → ℝ, ∃ v ∈ Submodule.span ℝ
        (tangentConeAt ℝ {e | (e, q.1.2) ∈ S} q.1.1),
        (ContinuousLinearMap.pi fun j' : {j' // j ≤ j'} ↦
            (ContinuousLinearMap.proj j'.1).comp (ContinuousLinearMap.snd ℝ (Fin 0 → ℝ) _))
          (fibreDeriv (blendPoint r) ((q.1.1, q.2.1), (q.1.2, q.2.2)) (v, 0)).1 = w) ∧
    Function.Injective (roomTest r G mid q) ∧
      (r (q.1.1, mid ((q.1.2, q.2.2), q.2.1)), mid ((q.1.2, q.2.2), q.2.1)) ∈ U) <| by
    rintro p ⟨hp, hpt⟩ c hc
    have hx := hdiag p.1 p.2 hp hpt c hc
    have hcx₁ : Continuous fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
        ((q.1.1, (1 : ℝ)), (q.1.2, mid ((q.1.2, q.2.2), q.2.1))) := by fun_prop
    obtain ⟨htest, hU⟩ := continuousAt_roomTest hG hp hx (hmid p.2 c)
    filter_upwards [((by fun_prop : Continuous fun q : (((Fin 0 → ℝ) × (Fin d → ℝ)) × P) × ℝ × P ↦
        ((q.1.1, q.2.1), (q.1.2, q.2.2))).continuousAt (x := (p, c, p.2))).eventually
        (G.open_source.eventually_mem hx),
      (hcx₁.continuousAt (x := (p, c, p.2))).eventually (G.open_source.eventually_mem
        (x := ((p.1, (1 : ℝ)), (p.2, mid ((p.2, p.2), c))))
          (by rw [hmid]; exact hdiag p.1 p.2 hp hpt 1 (right_mem_Icc.2 zero_le_one))),
      eventually_mem_interior hG hC₂ hC hx,
      eventually_surjective_times hG hS hp hx (hsub p.1 p.2 hp hpt),
      htest.eventually (CobordismLow.isOpen_setOfPred_injective.eventually_mem
        (injective_roomTest hG hp hx (hmid p.2 c))), hU] with q g₁ g₂ g₃ g₄ g₅ g₆ hqS
    exact ⟨⟨g₁, g₂⟩, g₃, fun j t ↦ g₄ j t hqS, g₅, g₆⟩
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_exists_preimage hG hS hC₂ hC hK hdiag
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
  have h := fun e a b (he : (e, a) ∈ S) (ht : e.2 ∈ C₁) (hd : dist a b < min δ₁ δ₂) c
    (hc : c ∈ Icc (0 : ℝ) 1) ↦
      h₁ (e, a) ⟨he, ht⟩ c hc b (hd.trans_le (min_le_left _ _)) he
  exact
    { mem_source := fun e a b he ht hd c hc ↦ (h e a b he ht hd c hc).1.1
      mem_interior := fun e a b he ht hd c hc ↦ (h e a b he ht hd c hc).2.1
      surjective := fun e a b he ht hd c hc j t hj w ↦ by
        obtain ⟨v, hv, hvw⟩ := (h e a b he ht hd c hc).2.2.1 j t hj fun j' ↦ w j'.1
        exact ⟨v, hv, fun j' hj' ↦ congrFun hvw ⟨j', hj'⟩⟩
      mem_mid := fun e a b he ht hd c hc ↦ (h e a b he ht hd c hc).1.2
      injOn := fun e a b he ht hd c hc ↦
        have hq := h e a b he ht hd c hc
        injOn_of_injective_roomTest hG he hq.1.2 hq.2.2.2.2 hq.2.2.2.1
      exists_preimage := fun y a b hy ht hd ↦ h₂ y a b hy ht (hd.trans_le (min_le_right _ _)) }

end TangleGeneral.Segal
