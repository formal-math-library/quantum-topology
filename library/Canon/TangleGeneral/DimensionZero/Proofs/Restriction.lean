import Canon.Lemmas.Bordism.ExtendedSimplexGeometry
import Canon.Lemmas.CobordismLow.Equivariant.FibreLiftEquivalence
import Canon.Lemmas.HigherCat.ExtendedSingular
import Canon.TangleGeneral.DimensionZero.Proofs.Spread
import Canon.TangleGeneral.Smoothing.Proofs.FaceExtension

/-!
# Restriction of spread configurations to the standard simplex

Restriction of spread configurations to the standard simplex lifts against the boundary
inclusions.  The curves of a configuration over the standard simplex and those given over the
hyperplanes of its faces form smooth data in the open set of tuples which never meet and are
ordered by their cells, and such data extend smoothly over the extended simplex within that set.

## Main results

* `TangleGeneral.DimensionZero.isWeakEquivalence_spreadRestrict`: restriction of spread
  configurations is a weak equivalence.
-/

open CategoryTheory Simplicial Opposite InfinityCat HigherBord
open Canon (TopologicalSimplex)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionZero

variable {d n : ℕ} {K : Fin d → SimplexCategory}

/-- The extended simplex of dimension zero is one point. -/
theorem subsingleton_extSimplex_zero (s t : ExtSimplex 0) : s = t := by
  refine ExtSimplex.ext (funext fun i => ?_)
  rw [Fin.eq_zero i]
  exact (show s.1 0 = 1 by simpa using s.2).trans (show 1 = t.1 0 by simpa using t.2.symm)

/-- Every configuration over the point is a restriction. -/
theorem exists_restrict_eq_zero (σ : Labelled K 0) : ∃ ρ : Spread K 0, ρ.restrict = σ := by
  classical
  let e : Curve d 0 → ExtCurve d 0 := fun c =>
    ⟨fun _ => c.toFun (stdSimplex.vertex 0), ExtSimplex.isSmooth_const _⟩
  have he : ∀ c, (e c).restrict = c := fun c =>
    Curve.ext (funext fun t => congrArg c.toFun (Subtype.ext ((congrArg Subtype.val
      (subsingleton_extSimplex_zero (ExtCurve.extPoint (stdSimplex.vertex 0))
        (ExtCurve.extPoint t)) :))))
  refine ⟨⟨σ.points.image fun a => (e a.1, a.2), fun x hx y hy s h => ?_,
    fun x hx y hy i h s => ?_⟩, Labelled.ext (Finset.ext fun x => ?_)⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    rw [σ.eq_of_toFun_eq a ha b hb _ h]
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hy
    exact σ.lt_of_cell_lt a ha b hb i h _
  · simp only [Spread.restrict, Finset.image_image, Finset.mem_image, Function.comp_apply, he,
      Prod.mk.eta, exists_eq_right]

/-- The tuples of points which never meet and are ordered by their cells form an open set. -/
theorem isOpen_orderedTuples {ι : Type*} [Finite ι] (κ : ι → DeltaN.Cell K) :
    IsOpen ({x | ∀ a b : ι, (a ≠ b → x a ≠ x b) ∧ ∀ i, κ a i < κ b i → x a i < x b i} :
      Set (ι → Fin d → ℝ)) := by
  simp only [Set.ofPred_forall, Set.ofPred_and]
  refine isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => IsOpen.inter ?_ ?_
  · exact isOpen_iInter_of_finite fun _ => isOpen_ne_fun (continuous_apply a) (continuous_apply b)
  · exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply_apply a i) (continuous_apply_apply b i)

/-- Two curves over one cell in configurations with a common face agree there when they meet at
its first vertex. -/
theorem toFun_map_eq_of_spatial_eq {m : ℕ} {ρ ρ' : Spread K n} {f g : Fin (m + 1) → Fin (n + 1)}
    (hfg : ρ.spatial f = ρ'.spatial g) {c c' : ExtCurve d n} {κ : DeltaN.Cell K}
    (hc : (c, κ) ∈ ρ.points) (hc' : (c', κ) ∈ ρ'.points)
    (h : c.toFun (ExtSimplex.vertex (f 0)) = c'.toFun (ExtSimplex.vertex (g 0)))
    (w : ExtSimplex m) : c.toFun (ExtSimplex.map f w) = c'.toFun (ExtSimplex.map g w) := by
  classical
  have e := (ρ.spatial f).eq_of_toFun_eq _
    (Spread.mem_spatial.2 ⟨c, hc, rfl⟩ : (c.spatial f, κ) ∈ (ρ.spatial f).points) _
    (hfg ▸ Spread.mem_spatial.2 ⟨c', hc', rfl⟩ : (c'.spatial g, κ) ∈ (ρ.spatial f).points)
    (ExtSimplex.vertex 0) (by
      change c.toFun (ExtSimplex.map f _) = c'.toFun (ExtSimplex.map g _)
      simpa only [ExtSimplex.map_vertex] using h)
  exact congrArg (fun γ : ExtCurve d m × DeltaN.Cell K => γ.1.toFun w) e

/-- Curves over the extended simplex which restrict to the curves of a configuration and to
those given over its faces, never meet and are ordered by their cells form a spread configuration
with these restrictions. -/
theorem exists_spread_of_curves (σ : Labelled K (n + 1)) (τ : Fin (n + 2) → Spread K n)
    (hτσ : ∀ j, (τ j).restrict = σ.pull fun k => stdSimplex.vertex (j.succAbove k))
    (c : Fin (n + 2) → σ.points → ExtCurve d n) (hcmem : ∀ j a, (c j a, a.1.2) ∈ (τ j).points)
    (hcres : ∀ j a, (c j a).restrict = a.1.1.pull fun k => stdSimplex.vertex (j.succAbove k))
    (ec : σ.points → ExtCurve d (n + 1)) (hres : ∀ a, (ec a).restrict = a.1.1)
    (hsp : ∀ j a, (ec a).spatial j.succAbove = c j a)
    (hne : ∀ a b s, (ec a).toFun s = (ec b).toFun s → a = b)
    (hlt : ∀ (a b : σ.points) i, a.1.2 i < b.1.2 i → ∀ s, (ec a).toFun s i < (ec b).toFun s i) :
    ∃ ρ : Spread K (n + 1), ρ.restrict = σ ∧ ∀ j, ρ.spatial j.succAbove = τ j := by
  classical
  let ρ : Spread K (n + 1) :=
    { points := Finset.univ.image fun a => (ec a, a.1.2)
      eq_of_toFun_eq := fun x hx y hy s h => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
        rw [hne a b s h]
      lt_of_cell_lt := fun x hx y hy i h s => by
        obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hx
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hy
        exact hlt a b i h s }
  refine ⟨ρ, Labelled.ext (Finset.ext fun x => ?_), fun j => Spread.ext (Finset.ext fun x => ?_)⟩
  · simp only [ρ, Spread.restrict, Finset.image_image, Finset.mem_image, Finset.mem_univ,
      true_and, Function.comp_apply, hres]
    exact ⟨fun ⟨a, e⟩ => e ▸ a.2, fun hx => ⟨⟨x, hx⟩, rfl⟩⟩
  · simp only [ρ, Spread.spatial, Finset.image_image, Finset.mem_image, Finset.mem_univ,
      true_and, Function.comp_apply, hsp]
    refine ⟨fun ⟨a, e⟩ => e ▸ hcmem j a, fun hx => ?_⟩
    have hxr : (x.1.restrict, x.2) ∈ (τ j).restrict.points := Spread.mem_restrict.2 ⟨_, hx, rfl⟩
    rw [hτσ j] at hxr
    obtain ⟨γ, hγ, e⟩ := Labelled.mem_pull.1 hxr
    refine ⟨⟨(γ, x.2), hγ⟩, (τ j).eq_of_toFun_eq _ (hcmem j ⟨(γ, x.2), hγ⟩) _ hx
      (ExtCurve.extPoint (stdSimplex.vertex 0)) ?_⟩
    exact congrArg (fun δ : Curve d n => δ.toFun (stdSimplex.vertex 0))
      ((hcres j ⟨(γ, x.2), hγ⟩).trans e)

/-- Over a face the curves restricting to distinct curves of a configuration never meet. -/
theorem eq_of_toFun_eq_face {σ : Labelled K (n + 1)} {ρ : Spread K n}
    {f : Fin (n + 1) → TopologicalSimplex (n + 1)} {a b : σ.points} {c c' : ExtCurve d n}
    (hc : (c, a.1.2) ∈ ρ.points) (hc' : (c', b.1.2) ∈ ρ.points) (ha : c.restrict = a.1.1.pull f)
    (hb : c'.restrict = b.1.1.pull f) {s : ExtSimplex n} (h : c.toFun s = c'.toFun s) : a = b := by
  have e : c = c' := congrArg Prod.fst (ρ.eq_of_toFun_eq _ hc _ hc' s h)
  have e' := congrArg (fun γ : Curve d n => γ.toFun (stdSimplex.vertex 0))
    (ha.symm.trans ((congrArg ExtCurve.restrict e).trans hb))
  exact Subtype.ext (σ.eq_of_toFun_eq _ a.2 _ b.2 _ e')

/-- A configuration over a face which restricts to the face of a configuration has a curve over
the same cell restricting to the face of each of its curves. -/
theorem exists_curve_over_face {σ : Labelled K (n + 1)} {ρ : Spread K n}
    {f : Fin (n + 1) → TopologicalSimplex (n + 1)} (hρ : ρ.restrict = σ.pull f) (a : σ.points) :
    ∃ c, (c, a.1.2) ∈ ρ.points ∧ c.restrict = a.1.1.pull f := by
  refine (Spread.mem_restrict (b := (a.1.1.pull _, a.1.2))).1 ?_
  rw [hρ]
  exact Labelled.mem_pull.2 ⟨a.1.1, a.2, rfl⟩

/-- A curve over a face restricting to the face of a curve follows, on the simplex, the functions
extending that curve. -/
theorem toFun_eq_apply_map {γ : Curve d (n + 1)} {G : (Fin (n + 2) → ℝ) → Fin d → ℝ}
    (hG : ∀ t : TopologicalSimplex (n + 1), G t.1 = γ.toFun t) {c : ExtCurve d n}
    {j : Fin (n + 2)} (hc : c.restrict = γ.pull fun k => stdSimplex.vertex (j.succAbove k))
    {s : ExtSimplex n} (hs : ∀ i, 0 ≤ s.1 i) :
    c.toFun s = G (ExtSimplex.map j.succAbove s).1 := by
  have h := congrArg (fun δ : Curve d n => δ.toFun ⟨s.1, hs, s.2⟩) hc
  refine h.trans ((hG _).symm.trans (congrArg G ?_))
  exact congrArg Subtype.val
    (ExtCurve.extPoint_affinePoint j.succAbove (⟨s.1, hs, s.2⟩ : TopologicalSimplex n))

/-- **Lifting a configuration**: a configuration over the standard simplex and spread
configurations over its faces which restrict to its faces and agree with each other come from one
spread configuration. -/
theorem exists_spread_lift (σ : Labelled K (n + 1)) (τ : Fin (n + 2) → Spread K n)
    (hτσ : ∀ j, (τ j).restrict = σ.pull fun k => stdSimplex.vertex (j.succAbove k))
    (hττ : ∀ (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)), j < k → y.1 j = 0 → y.1 k = 0 →
      ∃ (m : ℕ) (f g : Fin (m + 1) → Fin (n + 1)) (w : ExtSimplex m),
        (τ j).spatial f = (τ k).spatial g ∧ j.succAbove ∘ f = k.succAbove ∘ g ∧
          ExtSimplex.faceProj j y = ExtSimplex.map f w ∧
            ExtSimplex.faceProj k y = ExtSimplex.map g w) :
    ∃ ρ : Spread K (n + 1), ρ.restrict = σ ∧ ∀ j, ρ.spatial j.succAbove = τ j := by
  classical
  choose G hG hGa using fun a : σ.points => a.1.1.exists_smooth
  choose c hcmem hcres using fun j a => exists_curve_over_face (hτσ j) a
  have hcG : ∀ j a (s : ExtSimplex n), (∀ i, 0 ≤ s.1 i) →
      (c j a).toFun s = G a (ExtSimplex.map j.succAbove s).1 :=
    fun j a s hs => toFun_eq_apply_map (hGa a) (hcres j a) hs
  have hv : ∀ {m : ℕ} (i k : Fin (m + 1)), 0 ≤ (ExtSimplex.vertex i).1 k := fun i k => by
    simp only [ExtSimplex.vertex, Pi.single_apply]
    split_ifs <;> norm_num
  have hP := isOpen_orderedTuples (d := d) fun a : σ.points => a.1.2
  obtain ⟨F, hF, hFG, hFb, hFP⟩ := exists_isSmooth_extension
    (G := fun y (a : σ.points) => G a y)
    (b := fun j s (a : σ.points) => (c j a).toFun (ExtSimplex.faceProj j s))
    (contDiff_pi.2 hG)
    (fun j => by
      choose H hH hHs using fun a => ((c j a).smooth.comp_map (Function.invFun j.succAbove))
      exact ⟨fun y a => H a y, contDiff_pi.2 hH, fun s => funext fun a => hHs a s⟩)
    (fun j k s hj hk => by
      wlog hjk : j < k generalizing j k
      · rcases (not_lt.1 hjk).eq_or_lt with rfl | h
        · rfl
        · exact (this k j hk hj h).symm
      obtain ⟨m, f, g, w, hfg, hfg', hwf, hwg⟩ := hττ j k s hjk hj hk
      funext a
      rw [hwf, hwg]
      refine toFun_map_eq_of_spatial_eq hfg (hcmem j a) (hcmem k a) ?_ w
      simp only [hcG _ a _ (hv _), ExtSimplex.map_vertex]
      exact congrArg (fun i => G a (ExtSimplex.vertex i).1) (congrFun hfg' 0))
    (fun j s hs hj => by
      funext a
      have hs' : ∀ i, 0 ≤ (ExtSimplex.faceProj j s).1 i := fun i => by
        rw [← ExtSimplex.map_succAbove_val_succAbove j _ i, ExtSimplex.map_faceProj j s hj]
        exact hs _
      exact (hcG j a _ hs').trans (by rw [ExtSimplex.map_faceProj j s hj]))
    hP
    (fun s hs a b => by
      change (a ≠ b → G a s.1 ≠ G b s.1) ∧ ∀ i, a.1.2 i < b.1.2 i → G a s.1 i < G b s.1 i
      rw [show G a s.1 = _ from hGa a ⟨s.1, hs, s.2⟩,
        show G b s.1 = _ from hGa b ⟨s.1, hs, s.2⟩]
      exact ⟨fun hab h => hab (Subtype.ext (σ.eq_of_toFun_eq _ a.2 _ b.2 _ h)),
        fun i h => σ.lt_of_cell_lt _ a.2 _ b.2 i h _⟩)
    (fun j s _ a b => ⟨fun hab h => hab
        (eq_of_toFun_eq_face (hcmem j a) (hcmem j b) (hcres j a) (hcres j b) h),
      fun i h => (τ j).lt_of_cell_lt _ (hcmem j a) _ (hcmem j b) i h _⟩)
  obtain ⟨H, hH, hHF⟩ := hF
  let ec : σ.points → ExtCurve d (n + 1) := fun a =>
    ⟨fun s => F s a, fun y => H y a, contDiff_pi.1 hH a, fun s => congrFun (hHF s) a⟩
  have hres : ∀ a, (ec a).restrict = a.1.1 := fun a => Curve.ext (funext fun t =>
    (congrFun (hFG (ExtCurve.extPoint t) t.2.1) a).trans (hGa a t))
  have hsp : ∀ j a, (ec a).spatial j.succAbove = c j a := fun j a => ExtCurve.ext (funext fun z =>
    (congrFun (hFb j _ (ExtSimplex.map_succAbove_val_self j z)) a).trans
      (congrArg (c j a).toFun (ExtSimplex.faceProj_map j z)))
  exact exists_spread_of_curves σ τ hτσ c hcmem hcres ec hres hsp
    (fun a b s h => by_contra fun hab => (hFP s a b).1 hab h) fun a b i h s => (hFP s a b).2 i h

/-- Two faces of a boundary meet in a common face, which holds the points on both of their
hyperplanes. -/
theorem exists_common_face (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)) (hjk : j < k)
    (hj : y.1 j = 0) (hk : y.1 k = 0) :
    ∃ (m : ℕ) (f g : Fin (m + 1) → Fin (n + 1)) (w : ExtSimplex m),
      (∀ {S : SSet.{0}} (φ : (∂Δ[n + 1] : SSet.{0}) ⟶ S),
        ∃ f' g' : ⦋m⦌ ⟶ ⦋n⦌, ⇑f'.toOrderHom = f ∧ ⇑g'.toOrderHom = g ∧
          S.map f'.op (SSet.yonedaEquiv (SSet.boundary.ι j ≫ φ)) =
            S.map g'.op (SSet.yonedaEquiv (SSet.boundary.ι k ≫ φ))) ∧
      j.succAbove ∘ f = k.succAbove ∘ g ∧
        ExtSimplex.faceProj j y = ExtSimplex.map f w ∧
          ExtSimplex.faceProj k y = ExtSimplex.map g w := by
  obtain _ | n := n
  · exfalso
    have h2 := y.2
    fin_cases j <;> fin_cases k <;> simp_all [Fin.sum_univ_two]
  have hu := ExtSimplex.map_faceProj j y hj
  have hu0 : (ExtSimplex.faceProj j y).1 (k.pred (Fin.ne_zero_of_lt hjk)) = 0 := by
    have := ExtSimplex.map_succAbove_val_succAbove j (ExtSimplex.faceProj j y)
      (k.pred (Fin.ne_zero_of_lt hjk))
    rw [hu, Fin.succAbove_pred_of_lt j k hjk] at this
    rw [← this, hk]
  have hw := ExtSimplex.map_faceProj _ _ hu0
  refine ⟨n, (k.pred (Fin.ne_zero_of_lt hjk)).succAbove,
    (j.castPred (Fin.ne_last_of_lt hjk)).succAbove,
    ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y),
    fun {S} φ => ?_, funext fun i => ?_, hw.symm, ?_⟩
  · have hδ : SSet.stdSimplex.δ (k.pred (Fin.ne_zero_of_lt hjk)) ≫ SSet.boundary.ι j =
        SSet.stdSimplex.δ (j.castPred (Fin.ne_last_of_lt hjk)) ≫ SSet.boundary.ι.{0} k := by
      rw [← cancel_mono (∂Δ[n + 2] : (Δ[n + 2] : SSet.{0}).Subcomplex).ι]
      simp only [Category.assoc, SSet.boundary.ι_ι]
      exact (SSet.stdSimplex.δ_comp_δ' (i := j.castPred (Fin.ne_last_of_lt hjk))
        (j := k) (by simpa using hjk)).symm
    have hc := congrArg (fun δ => SSet.yonedaEquiv (δ ≫ φ)) hδ
    simp only [Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp] at hc
    exact ⟨_, _, rfl, rfl, hc⟩
  · exact (congrArg (fun θ => θ.toOrderHom i) (SimplexCategory.δ_comp_δ' (n := n)
      (i := j.castPred (Fin.ne_last_of_lt hjk)) (j := k) (by simpa using hjk))).symm
  · rw [← ExtSimplex.faceProj_map k (ExtSimplex.map (j.castPred (Fin.ne_last_of_lt hjk)).succAbove
      (ExtSimplex.faceProj (k.pred (Fin.ne_zero_of_lt hjk)) (ExtSimplex.faceProj j y))),
      HigherCat.map_succAbove_map_succAbove j k hjk, hw, hu]

/-- **Restriction of spread configurations lifts against the boundary inclusions.** -/
theorem hasLiftingProperty_spreadRestrict (K : Fin d → SimplexCategory) (n : ℕ) :
    HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{0}).Subcomplex).ι (spreadRestrict K) := by
  refine ⟨fun {f b} sq => ?_⟩
  let σ : Labelled K n := SSet.yonedaEquiv b
  obtain _ | n := n
  · obtain ⟨ρ, hρ⟩ := exists_restrict_eq_zero σ
    refine CommSq.HasLift.mk'
      ⟨SSet.yonedaEquiv.symm (show (spread K) _⦋0⦌ from ρ), SSet.boundary.hom_ext₀, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hρ
  let τ : Fin (n + 2) → Spread K n := fun j => SSet.yonedaEquiv (SSet.boundary.ι j ≫ f)
  have hτσ : ∀ j, (τ j).restrict = σ.pull fun k => stdSimplex.vertex (j.succAbove k) := fun j => by
    have h : SSet.stdSimplex.δ j ≫ b = SSet.boundary.ι j ≫ f ≫ spreadRestrict K := by
      rw [sq.w, ← Category.assoc, SSet.boundary.ι_ι]
    have h2 := congrArg SSet.yonedaEquiv h
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp] at h2
    exact h2.symm
  have hττ : ∀ (j k : Fin (n + 2)) (y : ExtSimplex (n + 1)), j < k → y.1 j = 0 → y.1 k = 0 →
      ∃ (m : ℕ) (f g : Fin (m + 1) → Fin (n + 1)) (w : ExtSimplex m),
        (τ j).spatial f = (τ k).spatial g ∧ j.succAbove ∘ f = k.succAbove ∘ g ∧
          ExtSimplex.faceProj j y = ExtSimplex.map f w ∧
            ExtSimplex.faceProj k y = ExtSimplex.map g w := fun j k y hjk hj hk => by
    obtain ⟨m, f₀, g₀, w, hδ, h'⟩ := exists_common_face j k y hjk hj hk
    obtain ⟨f', g', rfl, rfl, hc⟩ := hδ f
    exact ⟨m, _, _, w, hc, h'⟩
  obtain ⟨ρ, hρ, hρτ⟩ := exists_spread_lift σ τ hτσ hττ
  refine CommSq.HasLift.mk'
    { l := SSet.yonedaEquiv.symm (show (spread K) _⦋n + 1⦌ from ρ)
      fac_left := SSet.boundary.hom_ext fun j => ?_
      fac_right := ?_ }
  · apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply]
    exact hρτ j
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hρ

/-- **Restriction of spread configurations to the standard simplex is a weak equivalence.** -/
theorem isWeakEquivalence_spreadRestrict (K : Fin d → SimplexCategory) :
    HigherCat.IsWeakEquivalence (spreadRestrict K) := by
  have h : (MorphismProperty.monomorphisms SSet.{0}).rlp (spreadRestrict K) := by
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    exact hasLiftingProperty_spreadRestrict K n
  exact CobordismLow.isWeakEquivalence_of_rlp
    fun i _ => h i (MorphismProperty.monomorphisms.infer_property i)

end TangleGeneral.DimensionZero
