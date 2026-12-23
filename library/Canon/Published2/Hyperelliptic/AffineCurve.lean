/-
The affine plane curve `y ^ 2 = p(x)` and its coordinates.
-/
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.FieldTheory.Separable
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The affine curve `y² = p(x)`

Let `p` be a polynomial without multiple roots.  Near a point of the curve `y ^ 2 = p(x)` with
`y ≠ 0` the function `x` is a local homeomorphism to the plane, and near a point with `p'(x) ≠ 0`
the function `y` is one.  The point is a holomorphic function of either.

## Main definitions

* `Published2.Hyperelliptic.affineCurve p`: the curve, a subset of `ℂ × ℂ`.
* `Published2.Hyperelliptic.coordinates p`: its standard coordinates.
-/

open Polynomial Set Filter Topology

namespace Published2.Hyperelliptic

section Fibre

variable {C S T R : Type*} [TopologicalSpace C] [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace R] {a : C → S} {b : C → T} {f : S → R} {g : T → R}

/-- If `g` is open, so is the projection to `S` of the fibre product of `f` and `g`. -/
theorem isOpenMap_of_fibre (h : IsInducing fun z => (a z, b z))
    (hs : ∀ s t, f s = g t → ∃ z, a z = s ∧ b z = t) (he : ∀ z, f (a z) = g (b z))
    (hf : Continuous f) (hg : IsOpenMap g) : IsOpenMap a := by
  refine isOpenMap_iff_nhds_le.2 fun z U hU => ?_
  rw [mem_map, h.nhds_eq_comap, nhds_prod_eq] at hU
  obtain ⟨V, hV, hVU⟩ := hU
  obtain ⟨N, hN, M, hM, hNM⟩ := mem_prod_iff.1 hV
  have hM' : f ⁻¹' (g '' M) ∈ 𝓝 (a z) :=
    hf.continuousAt (by rw [he z]; exact hg.image_mem_nhds hM)
  filter_upwards [hN, hM'] with s hs₁ ⟨t, ht, hst⟩
  obtain ⟨w, rfl, rfl⟩ := hs s t hst.symm
  exact hVU (hNM ⟨hs₁, ht⟩)

/-- If `g` is open, and injective near a point, then the projection to `S` of the fibre product of
`f` and `g` is a homeomorphism near the points over it. -/
theorem exists_chart_of_fibre [T0Space C] (h : IsInducing fun z => (a z, b z))
    (hs : ∀ s t, f s = g t → ∃ z, a z = s ∧ b z = t) (he : ∀ z, f (a z) = g (b z))
    (hf : Continuous f) (hg : IsOpenMap g) {z : C} {N : Set T} (hN : N ∈ 𝓝 (b z))
    (hgN : InjOn g N) : ∃ e : OpenPartialHomeomorph C S, z ∈ e.source ∧ ⇑e = a := by
  have hb : Continuous b := continuous_snd.comp h.continuous
  have ha : Continuous a := continuous_fst.comp h.continuous
  have : IsLocalHomeomorphOn a {z} := by
    rw [isLocalHomeomorphOn_iff_isOpenEmbedding_restrict]
    rintro _ rfl
    refine ⟨b ⁻¹' interior N, hb.continuousAt (interior_mem_nhds.2 hN), ?_⟩
    refine .of_continuous_injective_isOpenMap (ha.comp continuous_subtype_val) ?_
      ((isOpenMap_of_fibre h hs he hf hg).comp
        (isOpen_interior.preimage hb).isOpenMap_subtype_val)
    intro z w hzw
    have h₁ : a z = a w := hzw
    have h₂ : b z = b w := hgN (interior_subset z.2) (interior_subset w.2) (by
      rw [← he, ← he, h₁])
    exact Subtype.ext (h.injective (Prod.ext h₁ h₂))
  obtain ⟨e, he, hae⟩ := this z rfl
  exact ⟨e, he, hae.symm⟩

end Fibre

/-- A function is injective near a point where its derivative is not zero. -/
theorem exists_injOn {k : ℂ → ℂ} {k' a : ℂ} (h : HasStrictDerivAt k k' a) (h' : k' ≠ 0) :
    ∃ N ∈ 𝓝 a, InjOn k N :=
  have h := h.hasStrictFDerivAt_equiv h'
  ⟨_, (h.toOpenPartialHomeomorph k).open_source.mem_nhds h.mem_toOpenPartialHomeomorph_source,
    (h.toOpenPartialHomeomorph k).injOn⟩

/-- A continuous solution `h` of `k(h(t)) = m(t)` is holomorphic where `k'(h(t)) ≠ 0`. -/
theorem differentiableOn_of_comp_eq {h k m : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hh : ContinuousOn h W) (hk : ∀ t ∈ W, ∃ k' ≠ 0, HasStrictDerivAt k k' (h t))
    (hm : Differentiable ℂ m) (he : ∀ t ∈ W, k (h t) = m t) : DifferentiableOn ℂ h W := by
  intro t ht
  obtain ⟨k', hk', hkt⟩ := hk t ht
  refine DifferentiableAt.differentiableWithinAt ?_
  have h₁ : DifferentiableAt ℂ (hkt.localInverse k k' (h t) hk' ∘ m) t := by
    refine DifferentiableAt.comp t ?_ (hm t)
    rw [← he t ht]
    exact (hkt.to_localInverse hk').hasDerivAt.differentiableAt
  refine h₁.congr_of_eventuallyEq ?_
  have h₂ := (hh.continuousAt (hW.mem_nhds ht)).eventually (hkt.eventually_left_inverse hk')
  filter_upwards [h₂, hW.mem_nhds ht] with s hs hs'
  rw [Function.comp_apply, ← he s hs', hs]

/-- The affine plane curve `y ^ 2 = p(x)`. -/
def affineCurve (p : ℂ[X]) : Set (ℂ × ℂ) :=
  {z | z.2 ^ 2 = p.eval z.1}

/-- The standard coordinates of the curve `y ^ 2 = p(x)`: the function `x` on open sets where
`y ≠ 0` and it is injective, and the function `y` on open sets where `p'(x) ≠ 0` and it is
injective. -/
def coordinates (p : ℂ[X]) : Set (OpenPartialHomeomorph (affineCurve p) ℂ) :=
  {e | (∀ z ∈ e.source, e z = z.1.1 ∧ z.1.2 ≠ 0) ∨
    ∀ z ∈ e.source, e z = z.1.2 ∧ p.derivative.eval z.1.1 ≠ 0}

variable {p : ℂ[X]}

/-- If `p` has no multiple roots, every point of the curve has a standard coordinate. -/
theorem exists_mem_coordinates (hp : p.Separable) (z : affineCurve p) :
    ∃ e ∈ coordinates p, z ∈ e.source := by
  rcases eq_or_ne z.1.2 0 with h | h
  · have h₀ : p.eval z.1.1 = 0 := by rw [← z.2, h, zero_pow two_ne_zero]
    have h' : p.derivative.eval z.1.1 ≠ 0 := by
      simpa using hp.eval₂_derivative_ne_zero (RingHom.id ℂ) (x := z.1.1) (by simpa using h₀)
    have hd : p.natDegree ≠ 0 := fun h => h' (by rw [derivative_of_natDegree_zero h, eval_zero])
    obtain ⟨N, hN, hpN⟩ := exists_injOn (p.hasStrictDerivAt z.1.1) h'
    obtain ⟨e, he, hey⟩ := exists_chart_of_fibre (C := affineCurve p) (a := fun z => z.1.2)
      (b := fun z => z.1.1) (f := fun t : ℂ => t ^ 2) (g := fun t => p.eval t)
      ((Homeomorph.prodComm ℂ ℂ).isInducing.comp .subtypeVal)
      (fun s t h => ⟨⟨(t, s), h⟩, rfl, rfl⟩) (fun z => z.2) (by fun_prop)
      (p.isOpenQuotientMap_eval hd).isOpenMap hN hpN
    exact ⟨e.restrOpen {z | p.derivative.eval z.1.1 ≠ 0}
      (isOpen_ne_fun (by fun_prop) (by fun_prop)),
      .inr fun w hw => ⟨congrFun hey w, hw.2⟩, he, h'⟩
  · obtain ⟨N, hN, hpN⟩ := exists_injOn (hasStrictDerivAt_pow 2 z.1.2) (by simpa using h)
    obtain ⟨e, he, hex⟩ := exists_chart_of_fibre (C := affineCurve p) (a := fun z => z.1.1)
      (b := fun z => z.1.2) (f := fun t => p.eval t) (g := fun t : ℂ => t ^ 2)
      .subtypeVal (fun s t h => ⟨⟨(s, t), h.symm⟩, rfl, rfl⟩) (fun z => z.2.symm) (by fun_prop)
      (Complex.isOpenQuotientMap_pow 2).isOpenMap hN hpN
    exact ⟨e.restrOpen {z | z.1.2 ≠ 0} (isOpen_ne_fun (by fun_prop) (by fun_prop)),
      .inl fun w hw => ⟨congrFun hex w, hw.2⟩, he, h⟩

/-- The point of the curve is a holomorphic function of a standard coordinate. -/
theorem differentiableOn_symm {e : OpenPartialHomeomorph (affineCurve p) ℂ}
    (he : e ∈ coordinates p) : DifferentiableOn ℂ (fun t => (e.symm t).1) e.target := by
  have hc : ContinuousOn (fun t => (e.symm t).1) e.target :=
    continuous_subtype_val.comp_continuousOn e.continuousOn_symm
  rcases he with he | he
  · have h₁ : EqOn (fun t => (e.symm t).1.1) id e.target := fun t ht =>
      ((he _ (e.map_target ht)).1.symm.trans (e.right_inv ht))
    refine (differentiableOn_id.congr h₁).prodMk (differentiableOn_of_comp_eq (k := fun t => t ^ 2)
      (m := fun t => p.eval t) e.open_target (continuous_snd.comp_continuousOn hc) (fun t ht =>
        ⟨_, ?_, hasStrictDerivAt_pow 2 _⟩) p.differentiable fun t ht =>
          (e.symm t).2.trans (congrArg (fun s => p.eval s) (h₁ ht)))
    simpa using (he _ (e.map_target ht)).2
  · have h₁ : EqOn (fun t => (e.symm t).1.2) id e.target := fun t ht =>
      ((he _ (e.map_target ht)).1.symm.trans (e.right_inv ht))
    exact (differentiableOn_of_comp_eq (k := fun t => p.eval t) (m := fun t => t ^ 2) e.open_target
      (continuous_fst.comp_continuousOn hc) (fun t ht => ⟨_, (he _ (e.map_target ht)).2,
        p.hasStrictDerivAt _⟩) (by fun_prop) fun t ht =>
          (e.symm t).2.symm.trans (congrArg (· ^ 2) (h₁ ht))).prodMk (differentiableOn_id.congr h₁)

end Published2.Hyperelliptic
