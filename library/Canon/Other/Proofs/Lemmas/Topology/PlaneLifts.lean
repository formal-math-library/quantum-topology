import Canon.Other.Proofs.Lemmas.Topology.DiscSides
import Mathlib.Analysis.Convex.Contractible

/-!
# Lifts of an embedded plane to a simply connected covering

A simply connected space embedded as a flat closed subset lifts to a covering, one lift through
each point over it. Different lifts are disjoint, a compact set meets finitely many of them, and
in a simply connected covering each lift has two sides.

## Main results

* `Canon.PlaneLifts.exists_lift`: lifts exist and are determined by a point;
* `Canon.PlaneLifts.finite_meeting`: a compact set meets finitely many lifts;
* `Canon.PlaneLifts.not_joinedIn_compl_lift`: a lift has two sides.
-/

noncomputable section

open Set Filter Topology

namespace Canon.PlaneLifts

variable {E X P : Type*} [TopologicalSpace E] [TopologicalSpace X] [TopologicalSpace P]
  {p : E → X} {f : C(P, X)}

/-- Every compact set meets `f` inside the middle level of a product neighbourhood that lies over
the parameters. -/
def IsFlat (f : C(P, X)) : Prop :=
  ∀ K : Set X, IsCompact K → ∃ (φ : P × ℝ → X) (a : C(P, P)) (B : Set P), IsOpenEmbedding φ ∧
    IsCompact B ∧ (∀ y, φ (y, 0) = f (a y)) ∧ f ⁻¹' K ⊆ a '' interior B

section

variable [SimplyConnectedSpace P] [LocallyPathConnectedSpace P]

/-- Through every point over the embedded space passes one lift. -/
theorem exists_lift (hp : IsCoveringMap p) (f : C(P, X)) {w : P} {e : E} (he : p e = f w) :
    ∃! g : C(P, E), g w = e ∧ p ∘ g = f :=
  hp.existsUnique_continuousMap_lifts f w e he

omit [SimplyConnectedSpace P] [LocallyPathConnectedSpace P] in
/-- Lifts of the embedded space that meet are equal. -/
theorem lift_eq_of_apply_eq [PreconnectedSpace P] (hp : IsCoveringMap p)
    (hf : Function.Injective f) {g g' : C(P, E)}
    (hg : p ∘ g = f) (hg' : p ∘ g' = f) {w w' : P} (h : g w = g' w') : g = g' := by
  have hw : f w = f w' := by rw [← congrFun hg w, ← congrFun hg' w']; exact congrArg p h
  obtain rfl := hf hw
  exact ContinuousMap.ext (congrFun (hp.eq_of_comp_eq g.continuous g'.continuous
    (hg.trans hg'.symm) w h))

/-- A compact set of the covering meets only finitely many lifts. -/
theorem finite_meeting [T2Space X] (hp : IsCoveringMap p) (hf : IsClosedEmbedding f)
    {K : Set E} (hK : IsCompact K) :
    {g : C(P, E) | p ∘ g = f ∧ (range g ∩ K).Nonempty}.Finite := by
  have hK' : IsCompact (K ∩ p ⁻¹' range f) :=
    hK.inter_right (hf.isClosed_range.preimage hp.continuous)
  have hnear : ∀ x ∈ K ∩ p ⁻¹' range f, ∃ W ∈ 𝓝 x, ∀ g g' : C(P, E), p ∘ g = f → p ∘ g' = f →
      x ∈ range g → (range g' ∩ W).Nonempty → g' = g := by
    intro x hx
    obtain ⟨w, hw⟩ := hx.2
    obtain ⟨g₀, ⟨hg₀x, hg₀⟩, huniq⟩ := exists_lift hp f hw.symm
    obtain ⟨φ, hxφ, hφp⟩ := hp.isLocalHomeomorph x
    have hs : φ.source ∈ 𝓝 x := φ.open_source.mem_nhds hxφ
    obtain ⟨V, hV, hVsub⟩ := mem_map_iff_exists_image.1
      (show g₀ ⁻¹' φ.source ∈ map id (𝓝 w) by
        rw [map_id]
        exact g₀.continuous.continuousAt (hg₀x.symm ▸ hs))
    rw [hf.isEmbedding.nhds_eq_comap w, mem_comap] at hV
    obtain ⟨Vx, hVx, hVxV⟩ := hV
    refine ⟨φ.source ∩ p ⁻¹' Vx,
      inter_mem hs (hp.continuous.continuousAt (hw ▸ hVx)), fun g g' hg hg' hxg hmeet => ?_⟩
    obtain ⟨_, ⟨u, rfl⟩, hus, huV⟩ := hmeet
    have hu : u ∈ V := hVxV (show f u ∈ Vx by rw [← congrFun hg' u]; exact huV)
    have hgu : g' u = g₀ u := φ.injOn hus (hVsub ⟨u, hu, rfl⟩) (by
      have h1 := congrFun hg' u
      have h2 := congrFun hg₀ u
      simp only [Function.comp_apply, hφp] at h1 h2
      rw [h1, h2])
    obtain ⟨v, hv⟩ := hxg
    have hvw : v = w := hf.injective (by rw [← congrFun hg v, hw]; exact congrArg p hv)
    subst hvw
    rw [lift_eq_of_apply_eq hp hf.injective hg' hg₀ hgu, huniq g ⟨hv, hg⟩]
  choose! W hW hWg using hnear
  obtain ⟨t, ht, hcov⟩ := hK'.elim_nhds_subcover W hW
  refine (t.finite_toSet.biUnion (t := fun x => {g : C(P, E) | p ∘ g = f ∧ x ∈ range g})
    fun x _ => Set.Subsingleton.finite fun g₁ ⟨h₁, w₁, e₁⟩ g₂ ⟨h₂, w₂, e₂⟩ =>
      lift_eq_of_apply_eq hp hf.injective h₁ h₂ (e₁.trans e₂.symm)).subset ?_
  rintro g ⟨hg, _, ⟨u, rfl⟩, hu⟩
  obtain ⟨x, hx, hgx⟩ := mem_iUnion₂.1 (hcov ⟨hu, u, (congrFun hg u).symm⟩)
  obtain ⟨w, hw⟩ := (ht x hx).2
  obtain ⟨g₁, ⟨hg₁x, hg₁⟩, -⟩ := exists_lift hp f hw.symm
  refine mem_biUnion hx ⟨hg, ?_⟩
  rw [hWg x (ht x hx) g₁ g hg₁ hg ⟨w, hg₁x⟩ ⟨_, mem_range_self u, hgx⟩]
  exact ⟨w, hg₁x⟩

end

variable [ContractibleSpace P] [LocallyPathConnectedSpace P] [LocallyPathConnectedSpace (P × ℝ)]
  [T2Space P] [T2Space X] [SimplyConnectedSpace E]

/-- A chart of the base in which the embedded space is the middle level lifts to one of the
covering, and the two sides of the lift in it are not joined in the complement of the lift. -/
theorem not_joinedIn_compl_lift (hp : IsCoveringMap p) (hf : IsEmbedding f)
    (hflat : IsFlat f) {g : C(P, E)} (hg : p ∘ g = f) {ψ : C(P × ℝ, E)} (hψ : IsOpenEmbedding ψ)
    (hψf : ∀ q, p (ψ q) ∈ range f ↔ q.2 = 0) {z₀ : P} (hz₀ : ψ (z₀, 0) ∈ range g) {s : ℝ}
    (hs : 0 < s) : ¬ JoinedIn (range g)ᶜ (ψ (z₀, s)) (ψ (z₀, -s)) := by
  have : T2Space E := ⟨fun e e' h => by
    by_cases hpe : p e = p e'
    · exact hp.isSeparatedMap e e' hpe h
    · exact separated_by_continuous hp.continuous hpe⟩
  refine DiscSides.not_joinedIn_compl (Y := P) (fun K hK => ?_) hψ (fun q => ?_) z₀ hs
  · obtain ⟨φ, a, B, hφ, hB, hφ0, hsub⟩ := hflat (p '' K) (hK.image hp.continuous)
    obtain ⟨y₁⟩ := (inferInstance : Nonempty P)
    have hpe : p (g (a y₁)) = φ (y₁, 0) := by rw [hφ0, ← congrFun hg]; rfl
    obtain ⟨φ', ⟨hφ'0, hφ'p⟩, -⟩ := hp.existsUnique_continuousMap_lifts
      ⟨φ, hφ.continuous⟩ (y₁, (0 : ℝ)) (g (a y₁)) hpe
    have hplane : ∀ y, φ' (y, 0) = g (a y) := congrFun (hp.eq_of_comp_eq
      (g₁ := fun y => φ' (y, 0)) (g₂ := fun y => g (a y)) (φ'.continuous.comp (by fun_prop))
      (g.continuous.comp a.continuous) (funext fun y => by
        rw [Function.comp_apply, Function.comp_apply]
        exact (congrFun hφ'p (y, 0)).trans ((hφ0 y).trans (congrFun hg (a y)).symm)) y₁ hφ'0)
    have hφ'inj : Function.Injective φ' :=
      Function.Injective.of_comp (f := p) (hφ'p ▸ hφ.injective)
    refine ⟨φ', B, IsOpenEmbedding.of_continuous_injective_isOpenMap φ'.continuous hφ'inj
      (IsLocalHomeomorph.of_comp (show IsLocalHomeomorph
        (p ∘ φ') by rw [hφ'p]; exact hφ.isLocalHomeomorph) hp.isLocalHomeomorph
        φ'.continuous).isOpenMap, hB, fun y => ⟨a y, (hplane y).symm⟩, ?_⟩
    rintro _ ⟨⟨w, rfl⟩, hwK⟩
    obtain ⟨y, hy, rfl⟩ := hsub (show f w ∈ p '' K from ⟨g w, hwK, congrFun hg w⟩)
    exact ⟨(y, 0), ⟨hy, rfl⟩, hplane y⟩
  · refine ⟨fun ⟨w, hw⟩ => (hψf q).1 ⟨w, by rw [← hw, ← congrFun hg w]; rfl⟩, fun hq => ?_⟩
    obtain ⟨z, t⟩ := q
    obtain rfl : t = 0 := hq
    choose w hw using fun z : P => (hψf (z, 0)).2 rfl
    have hwc : Continuous w := hf.continuous_iff.2
      (by simpa [Function.comp_def, hw] using
        hp.continuous.comp (ψ.continuous.comp (f := fun z : P => (z, (0 : ℝ))) (by fun_prop)))
    refine ⟨w z, (congrFun (hp.eq_of_comp_eq (g₁ := fun z => ψ (z, 0)) (g₂ := fun z => g (w z))
      (ψ.continuous.comp (by fun_prop)) (g.continuous.comp hwc)
      (funext fun z => (hw z).symm.trans (congrFun hg (w z)).symm) z₀ ?_) z).symm⟩
    obtain ⟨v, hv⟩ := hz₀
    have hvw : v = w z₀ := hf.injective (by rw [hw, ← hv]; exact (congrFun hg v).symm)
    rw [← hvw, hv]

end Canon.PlaneLifts
