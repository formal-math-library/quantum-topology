import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GraphSubmanifold

/-!
# Fibrewise submanifolds inside a linear subspace

A set whose image under a linear map with a continuous linear left inverse is a fibrewise
submanifold is one: near each point it is the graph of the section of the image read by the left
inverse.

## Main results

* `TangleGeneral.Continuous.isFibrewiseSubmanifold_of_image`
-/

open Set Filter Canon.Bordism
open scoped Topology

namespace TangleGeneral.Continuous

universe u

variable {E E' : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {P : Type*} [TopologicalSpace P] {d : ℕ} {S : Set (E × P)}

omit [FiniteDimensional ℝ E'] in
/-- Tangent directions to a set inside the subspace fixed by a linear map are fixed by it. -/
theorem fixed_of_mem_tangentConeAt {s : Set E'} {x v : E'} (A : E' →L[ℝ] E')
    (hs : ∀ y ∈ s, A y = y) (hv : v ∈ tangentConeAt ℝ s x) : A v = v := by
  let g : E' →L[ℝ] E' := ContinuousLinearMap.id ℝ E' - A
  obtain ⟨α, F, hF, c, z, -, hz, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
  have h0 : ∀ᶠ a in F, g (c a • z a) = 0 := hz.mono fun a ha ↦ by
    by_cases hx : g x = 0
    · have hy : g (x + z a) = 0 := by simp [g, hs _ ha]
      rw [map_add, hx, zero_add] at hy
      simp [map_smul, hy]
    · exfalso
      have hcl : x ∈ closure s := mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩
      exact hx (closure_minimal (t := {y | g y = 0}) (fun y hy ↦ by simp [g, hs y hy])
        (isClosed_eq g.continuous continuous_const) hcl)
  have := tendsto_nhds_unique ((g.continuous.tendsto v).comp hlim)
    (tendsto_const_nhds.congr' (h0.mono fun a ha ↦ ha.symm))
  exact (sub_eq_zero.1 (by simpa [g] using this)).symm

/-- A set is a fibrewise submanifold when its image in a bigger space is one. -/
theorem isFibrewiseSubmanifold_of_image (ι : E →L[ℝ] E') (r : E' →L[ℝ] E)
    (hr : ∀ e, r (ι e) = e) (hS : IsFibrewiseSubmanifold d (Prod.map ι id '' S)) :
    IsFibrewiseSubmanifold d S := by
  intro p hp
  have hp' : (ι p.1, p.2) ∈ Prod.map ι id '' S := ⟨p, hp, rfl⟩
  set T' := Submodule.span ℝ
    (tangentConeAt ℝ {e | (e, p.2) ∈ Prod.map ι id '' S} (ι p.1)) with hT'
  have hfix : ∀ v ∈ T', ι (r v) = v := by
    intro v hv
    have hle : T' ≤ (LinearMap.eqLocus (ι.comp r).toLinearMap LinearMap.id) :=
      Submodule.span_le.2 fun w hw ↦ fixed_of_mem_tangentConeAt (ι.comp r)
        (by
          rintro y ⟨x, -, hxy⟩
          obtain rfl : ι x.1 = y := congrArg Prod.fst hxy
          exact congrArg ι (hr x.1)) hw
    exact hle hv
  obtain ⟨π₀, hπ₀⟩ := LinearMap.exists_leftInverse_of_injective T'.subtype T'.ker_subtype
  let π' : E' →L[ℝ] T' := π₀.toContinuousLinearMap
  have hπ' : ∀ x : T', π' x = x := fun x ↦ DFunLike.congr_fun hπ₀ x
  obtain ⟨O', W, σ', hO', hW, hpW, hσ', hval, huniq⟩ := hS.exists_graph hp' rfl π' hπ'
  let T : Submodule ℝ E := T'.map r.toLinearMap
  have hιT : ∀ x : T, ι (x : E) ∈ T' := fun ⟨x, y, hy, hxy⟩ ↦ by
    change ι x ∈ T'
    rw [← hxy]
    exact (hfix y hy).symm ▸ hy
  have hdim : Module.finrank ℝ T = d := by
    rw [← hS.finrank_span_tangentConeAt hp']
    have hinj : Function.Injective (r.toLinearMap.domRestrict T') := fun a b h ↦
      Subtype.ext (by rw [← hfix a a.2, ← hfix b b.2]; exact congrArg ι h)
    have hrange : T = (r.toLinearMap.domRestrict T').range :=
      (LinearMap.range_domRestrict ..).symm
    rw [hrange]
    exact (LinearEquiv.ofInjective _ hinj).finrank_eq.symm
  let π : E →L[ℝ] T := (r.comp (T'.subtypeL.comp (π'.comp ι))).codRestrict T fun x ↦
    ⟨_, (π' (ι x)).2, rfl⟩
  have hπ : ∀ x : T, π x = x := fun x ↦ Subtype.ext (by
    change r (π' (ι (x : E)) : E') = x
    rw [hπ' ⟨_, hιT x⟩]
    exact hr x)
  let j : T →L[ℝ] T' := (ι.comp T.subtypeL).codRestrict T' hιT
  have hjπ : ∀ x : E, j (π x) = π' (ι x) := fun x ↦ Subtype.ext (hfix _ (π' (ι x)).2)
  let O : Set (T × P) := (fun x ↦ (j x.1, x.2)) ⁻¹' O'
  have hO : IsOpen O := hO'.preimage (by fun_prop)
  let σ : T × P → E := fun x ↦ r (σ' (j x.1, x.2))
  have hσ : IsSmoothAlongFibres σ O := (hσ'.comp_right hO' j).comp_left r
  have hsec : ∀ x ∈ O, π (σ x) = x.1 := fun x hx ↦ by
    obtain ⟨⟨y, hy, hyx⟩, h⟩ := hval (j x.1, x.2) hx
    have hy1 : ι y.1 = σ' (j x.1, x.2) := congrArg Prod.fst hyx
    refine Subtype.ext ?_
    change r (π' (ι (r (σ' (j x.1, x.2)))) : E') = x.1
    rw [← hy1, hr, hy1, h]
    exact hr _
  obtain ⟨hs, hs'⟩ := isSmoothAlongFibres_graphChart (hπ := hπ) (hO := hO) (hσ := hσ)
    (hsec := hsec)
  refine ⟨(graphChart T π hπ O hO σ hσ hsec).restrOpen ((fun q ↦ (ι q.1, q.2)) ⁻¹' W)
      (hW.preimage (by fun_prop)), T, ⟨?_, hpW⟩, hdim, fun q _ ↦ rfl,
    hs.mono inter_subset_left, hs'.mono inter_subset_left, fun q hq ↦ ?_⟩
  · change (j (π p.1), p.2) ∈ O'
    rw [hjπ]
    exact (huniq _ hpW hp').1
  · refine Iff.trans ?_ (graphChart_mem_iff (hπ := hπ) (hO := hO) (hσ := hσ) (hsec := hsec)
      hq.1).symm
    change q ∈ S ↔ r (σ' (j (π q.1), q.2)) = q.1
    rw [hjπ]
    refine ⟨fun hqS ↦ ?_, fun h ↦ ?_⟩
    · rw [(huniq _ hq.2 ⟨q, hqS, rfl⟩).2, hr]
    · have hO'' : (π' (ι q.1), q.2) ∈ O' := by
        rw [← hjπ]
        exact hq.1
      obtain ⟨⟨y, hy, hyx⟩, -⟩ := hval _ hO''
      obtain rfl : y = q := Prod.ext (by
        rw [← hr y.1, show ι y.1 = σ' (π' (ι q.1), q.2) from congrArg Prod.fst hyx, h])
        ((congrArg Prod.snd hyx :) : y.2 = q.2)
      exact hy

end TangleGeneral.Continuous
