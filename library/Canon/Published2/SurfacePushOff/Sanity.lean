import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.DiscFrames
import Canon.Published2.SurfacePushOff
import Canon.RibbonGraph.Diagram
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# Tests for push-offs of surfaces in space

* A compact embedded piece of the surface is moved off itself for a short time.
* A coloured ribbon diagram is pushed to the positive side when its ribbons are pushed along their
  framing and its coupons to their front side.
* A horizontal square is pushed off itself by the upward translations, and not by the downward ones
  nor by the horizontal ones; with the other orientation it is pushed by the downward ones.
-/

namespace Published2.SurfacePushOffSanity

open scoped ContDiff Topology
open Set Filter RibbonGraphB

section Disjoint

variable {ι : Type*} {F : ι → ℝ × ℝ → ℝ × ℝ × ℝ} {K : ι → Set (ℝ × ℝ)}
  {Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}

/-- Near a point of a surface the points moved by a push-off and the time determine each other. -/
private theorem exists_injOn (h : IsSurfacePushOff F K Ψ) {i : ι} {q : ℝ × ℝ} (hq : q ∈ K i)
    (hF : ContDiffAt ℝ 1 (F i) q) :
    ∃ U ∈ 𝓝 (q, (0 : ℝ)), InjOn (fun z : (ℝ × ℝ) × ℝ => Ψ z.2 (F i z.1)) U := by
  obtain ⟨hΨ, h0, hpos⟩ := h
  let G : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun z => Ψ z.2 (F i z.1)
  have hG : ContDiffAt ℝ 1 G (q, 0) :=
    hΨ.contDiffAt.comp (q, (0 : ℝ)) (contDiffAt_snd.prodMk (hF.comp (q, (0 : ℝ)) contDiffAt_fst))
  have hs := hG.hasStrictFDerivAt one_ne_zero
  have h1 : fderiv ℝ (F i) q = (fderiv ℝ G (q, 0)).comp (ContinuousLinearMap.inl ℝ (ℝ × ℝ) ℝ) := by
    have e : F i = G ∘ fun z => (z, 0) := funext fun z => (h0 _).symm
    have := HasFDerivAt.comp q (g := G) (f := fun z => (z, (0 : ℝ))) hs.hasFDerivAt
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) q (0 : ℝ))
    rw [← e] at this
    exact this.fderiv
  have h2 : deriv (fun u => Ψ u (F i q)) 0 = fderiv ℝ G (q, 0) (0, 1) := by
    have := HasFDerivAt.comp (0 : ℝ) (g := G) (f := fun u => (q, u)) hs.hasFDerivAt
      (hasFDerivAt_prodMk_right (𝕜 := ℝ) q (0 : ℝ))
    exact this.hasDerivAt.deriv
  have hdet := (hpos i q hq).ne'
  rw [h1, h2] at hdet
  have hsurj : Function.Surjective (fderiv ℝ G (q, 0)) := fun y => by
    obtain ⟨x₁, x₂, x₃, hy⟩ := exists_combination_of_det3_ne_zero hdet y
    refine ⟨((x₁, x₂), x₃), ?_⟩
    have e : (((x₁, x₂), x₃) : (ℝ × ℝ) × ℝ) =
        x₁ • ((1, 0), 0) + x₂ • ((0, 1), 0) + x₃ • (0, 1) := by simp
    rw [e, map_add, map_add, map_smul, map_smul, map_smul, hy]
    rfl
  have hinj : Function.Injective (fderiv ℝ G (q, 0)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := (fderiv ℝ G (q, 0)).toLinearMap)
      (by simp)).2 hsurj
  let L := ContinuousLinearEquiv.ofBijective (fderiv ℝ G (q, 0)) (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 hsurj)
  have hL : HasStrictFDerivAt G (L : (ℝ × ℝ) × ℝ →L[ℝ] ℝ × ℝ × ℝ) (q, 0) := hs
  exact ⟨_, hL.eventually_left_inverse, fun x hx y hy hxy =>
    (Eq.symm hx).trans ((congrArg _ hxy).trans hy)⟩

/-- **A push-off moves the surface off itself**: for all small positive times a compact piece of the
surface which is embedded is disjoint from its image. -/
theorem eventually_disjoint (h : IsSurfacePushOff F K Ψ) {i : ι} (hK : IsCompact (K i))
    (hinj : InjOn (F i) (K i)) (hF : ∀ q ∈ K i, ContDiffAt ℝ 1 (F i) q) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), Disjoint (Ψ u '' (F i '' K i)) (F i '' K i) := by
  by_contra hne
  have := frequently_iff_neBot.1 (not_eventually.1 hne)
  set f := 𝓝[>] (0 : ℝ) ⊓ 𝓟 {u | ¬ Disjoint (Ψ u '' (F i '' K i)) (F i '' K i)} with hf
  let l := Ultrafilter.of f
  have hl : (l : Filter ℝ) ≤ f := Ultrafilter.of_le f
  have hbad : ∀ᶠ u in l, ¬ Disjoint (Ψ u '' (F i '' K i)) (F i '' K i) :=
    hl (mem_inf_of_right (mem_principal_self _))
  have hpos : ∀ᶠ u : ℝ in l, 0 < u := hl (mem_inf_of_left self_mem_nhdsWithin)
  have h0 : Tendsto id (l : Filter ℝ) (𝓝 0) := hl.trans (inf_le_left.trans nhdsWithin_le_nhds)
  have hex : ∀ u, ¬ Disjoint (Ψ u '' (F i '' K i)) (F i '' K i) →
      ∃ p ∈ K i, ∃ q ∈ K i, Ψ u (F i p) = F i q := fun u hu => by
    obtain ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, q, hq, e⟩ := Set.not_disjoint_iff.1 hu
    exact ⟨p, hp, q, hq, e.symm⟩
  choose! p hp q hq hpq using hex
  obtain ⟨x, hx, hpx⟩ := hK.ultrafilter_le_nhds (l.map p)
    (le_principal_iff.2 (hbad.mono fun u hu => hp u hu))
  obtain ⟨y, hy, hqy⟩ := hK.ultrafilter_le_nhds (l.map q)
    (le_principal_iff.2 (hbad.mono fun u hu => hq u hu))
  have hpx' : Tendsto p (l : Filter ℝ) (𝓝 x) := hpx
  have hqy' : Tendsto q (l : Filter ℝ) (𝓝 y) := hqy
  have h1 : Tendsto (fun u => Ψ u (F i (p u))) (l : Filter ℝ) (𝓝 (F i x)) := by
    have h2 := (h.1.continuous.tendsto (0, F i x)).comp
      (h0.prodMk_nhds ((hF x hx).continuousAt.tendsto.comp hpx'))
    simp only [h.2.1] at h2
    exact h2
  have hxy : x = y := hinj hx hy (tendsto_nhds_unique (h1.congr' (hbad.mono hpq))
    ((hF y hy).continuousAt.tendsto.comp hqy'))
  subst hxy
  obtain ⟨U, hU, hinjU⟩ := exists_injOn h hx (hF x hx)
  have h3 : ∀ᶠ u in l, (p u, u) ∈ U := (hpx'.prodMk_nhds h0) hU
  have h4 : ∀ᶠ u in l, (q u, (0 : ℝ)) ∈ U := (hqy'.prodMk_nhds tendsto_const_nhds) hU
  obtain ⟨u, hu, hu0, hu3, hu4⟩ := (hbad.and (hpos.and (h3.and h4))).exists
  have h5 := hinjU hu3 hu4 ((hpq u hu).trans (h.2.1 _).symm)
  exact hu0.ne' (congrArg Prod.snd h5)

end Disjoint

section Ribbon

universe v u

open CategoryTheory MonoidalCategory

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- **Pushing a ribbon graph along its framing.**  Let the deformation `Ψ` start at the identity,
move the core of every ribbon of a diagram in the direction of its framing, up to vectors tangent to
the core, and move every coupon to its front side.  Then `Ψ` is a push-off of the surface that
consists of the squares of the coupons and of bands around the cores, with the framing on their
front side. -/
theorem isSurfacePushOff_diagram (D : Diagram A B) {β : Fin D.graph.ribbons → ℝ → ℝ × ℝ × ℝ}
    (hβ : ∀ r, ContDiff ℝ ∞ (β r))
    (hβ' : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, 0 < det3 (deriv (D.strand r) s) (β r s) (D.framing r s))
    {Ψ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΨ : ContDiff ℝ 1 fun p : ℝ × ℝ × ℝ × ℝ => Ψ p.1 p.2)
    (h0 : ∀ x, Ψ 0 x = x)
    (hr : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b : ℝ,
      deriv (fun u => Ψ u (D.strand r s)) 0 = a • D.framing r s + b • deriv (D.strand r) s)
    (hc : ∀ c, ∀ q ∈ unitSquare, 0 < det3 (fderiv ℝ (D.plaque c) q (1, 0))
      (fderiv ℝ (D.plaque c) q (0, 1)) (deriv (fun u => Ψ u (D.plaque c q)) 0)) :
    IsSurfacePushOff (Sum.elim (fun r p => D.strand r p.1 + p.2 • β r p.1) D.plaque)
      (Sum.elim (fun _ => Icc 0 1 ×ˢ {0}) fun _ => unitSquare) Ψ := by
  refine ⟨hΨ, h0, ?_⟩
  rintro (r | c) q hq
  · obtain ⟨s, t⟩ := q
    obtain ⟨hs, rfl : t = 0⟩ := hq
    obtain ⟨a, ha, b, hab⟩ := hr r s hs
    have hγ := ((D.strand_contDiff r).differentiable (by simp) s).hasDerivAt.hasFDerivAt
    have h1 := HasFDerivAt.comp (s, (0 : ℝ)) (f := Prod.fst) hγ hasFDerivAt_fst
    have hβs := ((hβ r).differentiable (by simp) s).hasDerivAt.hasFDerivAt
    have h2 := HasFDerivAt.comp (s, (0 : ℝ)) (f := Prod.fst) hβs hasFDerivAt_fst
    have h3 := h1.add ((hasFDerivAt_snd (𝕜 := ℝ) (p := (s, (0 : ℝ)))).smul h2)
    have h4 : fderiv ℝ (fun p : ℝ × ℝ => D.strand r p.1 + p.2 • β r p.1) (s, 0) = _ := h3.fderiv
    have e₁ : fderiv ℝ (fun p : ℝ × ℝ => D.strand r p.1 + p.2 • β r p.1) (s, 0) (1, 0) =
        deriv (D.strand r) s := by rw [h4]; simp
    have e₂ : fderiv ℝ (fun p : ℝ × ℝ => D.strand r p.1 + p.2 • β r p.1) (s, 0) (0, 1) =
        β r s := by rw [h4]; simp
    have e₃ : det3 (deriv (D.strand r) s) (β r s) (deriv (D.strand r) s) = 0 := by
      simp only [det3]; ring
    simp only [Sum.elim_inl, e₁, e₂, zero_smul, add_zero]
    rw [hab, det3_add_right, det3_smul_right, det3_smul_right, e₃, mul_zero, add_zero]
    exact mul_pos ha (hβ' r s hs)
  · exact hc c q hq

end Ribbon

section Examples

/-- **The horizontal unit square**, oriented anticlockwise as seen from above, is pushed to its
positive side by the translations in the direction `v` exactly when `v` points upwards. -/
theorem isSurfacePushOff_square_iff (v : ℝ × ℝ × ℝ) :
    IsSurfacePushOff (fun (_ : Unit) q => (q.1, q.2, 0)) (fun _ => unitSquare)
      (fun u p => p + u • v) ↔ 0 < v.2.2 := by
  have h (q : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => (q.1, q.2, (0 : ℝ))) q =
      (ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod 0) :=
    (((ContinuousLinearMap.fst ℝ ℝ ℝ).prod ((ContinuousLinearMap.snd ℝ ℝ ℝ).prod
      (0 : ℝ × ℝ →L[ℝ] ℝ))).hasFDerivAt (x := q)).fderiv
  have h' (q : ℝ × ℝ × ℝ) : deriv (fun u : ℝ => q + u • v) 0 = v := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q).deriv
  simp only [IsSurfacePushOff, h, h']
  constructor
  · intro h1
    simpa [det3] using h1.2.2 () (0, 0) ⟨by simp, by simp⟩
  · exact fun h1 => ⟨by fun_prop, by simp, fun _ q _ => by simpa [det3] using h1⟩

/-- With the opposite orientation it is pushed by the translations that point downwards. -/
theorem isSurfacePushOff_reversed_iff (v : ℝ × ℝ × ℝ) :
    IsSurfacePushOff (fun (_ : Unit) q => (q.2, q.1, 0)) (fun _ => unitSquare)
      (fun u p => p + u • v) ↔ v.2.2 < 0 := by
  have h (q : ℝ × ℝ) : fderiv ℝ (fun q : ℝ × ℝ => (q.2, q.1, (0 : ℝ))) q =
      (ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0) :=
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (0 : ℝ × ℝ →L[ℝ] ℝ))).hasFDerivAt (x := q)).fderiv
  have h' (q : ℝ × ℝ × ℝ) : deriv (fun u : ℝ => q + u • v) 0 = v := by
    simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q).deriv
  simp only [IsSurfacePushOff, h, h']
  constructor
  · intro h1
    simpa [det3] using h1.2.2 () (0, 0) ⟨by simp, by simp⟩
  · exact fun h1 => ⟨by fun_prop, by simp, fun _ q _ => by simpa [det3] using h1⟩

/-- A family of translations that does not start at the identity is no push-off. -/
theorem not_isSurfacePushOff_start :
    ¬ IsSurfacePushOff (fun (_ : Unit) q => (q.1, q.2, 0)) (fun _ => unitSquare)
      (fun u p => p + (u + 1) • ((0, 0, 1) : ℝ × ℝ × ℝ)) := fun h => by
  simpa using h.2.1 0

end Examples

end Published2.SurfacePushOffSanity
