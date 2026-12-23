/-
Tests for the transversal intersection of two submanifolds at a point.
-/
import Canon.Lemmas.Bordism.Higher.Parametrization
import Canon.Lemmas.Bordism.Higher.Tangent
import Canon.Lemmas.Bordism.Higher.TangentField
import Canon.Lemmas.Links2.Submanifold.Corner
import Canon.Lemmas.Manifold.ClosedCriticalValues
import Canon.Manifold.Intersection
import Canon.Published2.EmbeddedCurve.Sanity
import Canon.Published2.Submanifold.Transversality

/-!
# Tests for the transversal intersection at a point

* In terms of equations: two regular zero sets intersect transversally when their differentials are
  jointly onto; two plane curves when the differentials of their equations are independent.
* The intersection is near the point a submanifold whose codimension is the sum of the two.
* Parametrised submanifolds intersect transversally at all common points exactly when the
  parametrisations are transverse maps.
* The two axes of the plane intersect transversally, an axis and a parabola tangent to it do not,
  nor do two lines in space.
-/

namespace Published2.SubmanifoldSanity

open Submanifold HigherBord Set Filter Topology EmbeddedCurveSanity
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S T : Set E} {x : E}

/-- Two linear maps onto their targets are jointly onto exactly when their kernels span. -/
theorem ker_sup_ker_eq_top_iff {V W W' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W]
    [Module ℝ W] [AddCommGroup W'] [Module ℝ W'] {f : V →ₗ[ℝ] W} {g : V →ₗ[ℝ] W'}
    (hf : Function.Surjective f) (hg : Function.Surjective g) :
    LinearMap.ker f ⊔ LinearMap.ker g = ⊤ ↔ Function.Surjective (f.prod g) := by
  refine ⟨fun h ⟨a, b⟩ => ?_, fun h => eq_top_iff.2 fun v _ => ?_⟩
  · obtain ⟨u, rfl⟩ := hf a
    obtain ⟨v, rfl⟩ := hg b
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.1 (h ▸ Submodule.mem_top : u - v ∈ _)
    refine ⟨u - p, Prod.ext ?_ ?_⟩
    · simp [LinearMap.mem_ker.1 hp]
    · rw [show u - p = v + q by rw [sub_eq_iff_eq_add, add_assoc, add_comm q p, hpq]; abel]
      simp [LinearMap.mem_ker.1 hq]
  · obtain ⟨w, hw⟩ := h (0, g v)
    refine Submodule.mem_sup.2 ⟨w, congrArg Prod.fst hw, v - w, ?_, by abel⟩
    have h1 : g w = g v := congrArg Prod.snd hw
    simp [h1]

/-- Near a point of a regular zero set the set is a submanifold. -/
theorem exists_isSubmanifold [FiniteDimensional ℝ E] {c : ℕ} {F : E → Fin c → ℝ}
    (hF : IsLocalEquation S x F) : ∃ U, IsOpen U ∧ x ∈ U ∧ ∃ k, c + k = Module.finrank ℝ E ∧
      IsSubmanifold k (S ∩ U) := by
  have hd : Continuous (fderiv ℝ F) := hF.1.continuous_fderiv (by simp)
  obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hF.eventually_isLocalEquation.and
    (hd.continuousAt.eventually (ClosedCriticalValues.eventually_surjective hF.2.1)))
  have hk := hF.finrank_ker_add
  exact ⟨U, hUo, hxU, _, (add_comm _ _).trans hk, fun y hy =>
    ⟨c, F, (add_comm _ _).trans hk, ((hU y hy.2).1 (hU y hy.2).2).inter_open hUo hy.2⟩⟩

/-- The part of a submanifold in a smaller open set is a submanifold. -/
theorem isSubmanifold_inter_of_subset {k : ℕ} {U V : Set E} (h : IsSubmanifold k (S ∩ U))
    (hV : IsOpen V) (hVU : V ⊆ U) : IsSubmanifold k (S ∩ V) := fun y hy => by
  obtain ⟨c, F, hc, hF⟩ := h y ⟨hy.1, hVU hy.2⟩
  refine ⟨c, F, hc, ?_⟩
  rw [← inter_eq_right.2 hVU, ← inter_assoc]
  exact hF.inter_open hV hy.2

/-- Link. Two sets intersect transversally at a common point exactly when they are near it zero sets
of smooth maps whose differentials at the point are jointly onto. -/
theorem intersectTransversallyAt_iff [FiniteDimensional ℝ E] :
    IntersectTransversallyAt S T x ↔ x ∈ S ∩ T ∧ ∃ (c d : ℕ) (F : E → Fin c → ℝ)
      (G : E → Fin d → ℝ), IsLocalEquation S x F ∧ IsLocalEquation T x G ∧
        Function.Surjective fun v => (fderiv ℝ F x v, fderiv ℝ G x v) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  refine and_congr_right fun hx => ⟨?_, ?_⟩
  · rintro ⟨⟨U, hU, k, l, hS, hT⟩, h⟩
    obtain ⟨V, hVU, hV, hxV⟩ := mem_nhds_iff.1 hU
    obtain ⟨c, F, -, hF⟩ := hS x ⟨hx.1, hVU hxV⟩
    obtain ⟨d, G, -, hG⟩ := hT x ⟨hx.2, hVU hxV⟩
    have h1 : ∀ M : Set E, M ∩ U ∩ V = M ∩ V := fun M => by
      rw [inter_assoc, inter_eq_right.2 hVU]
    have hF' : IsLocalEquation S x F :=
      (isLocalEquation_inter_iff hV hxV F).1 (h1 S ▸ hF.inter_open hV hxV)
    have hG' : IsLocalEquation T x G :=
      (isLocalEquation_inter_iff hV hxV G).1 (h1 T ▸ hG.inter_open hV hxV)
    rw [tangentSpace_eq_ker hF' hx.1, tangentSpace_eq_ker hG' hx.2] at h
    exact ⟨c, d, F, G, hF', hG', (ker_sup_ker_eq_top_iff hF'.2.1 hG'.2.1).1 h⟩
  · rintro ⟨c, d, F, G, hF, hG, h⟩
    obtain ⟨U, hU, hxU, k, -, hk⟩ := exists_isSubmanifold hF
    obtain ⟨V, hV, hxV, l, -, hl⟩ := exists_isSubmanifold hG
    refine ⟨⟨U ∩ V, (hU.inter hV).mem_nhds ⟨hxU, hxV⟩, k, l,
      isSubmanifold_inter_of_subset hk (hU.inter hV) inter_subset_left,
      isSubmanifold_inter_of_subset hl (hU.inter hV) inter_subset_right⟩, ?_⟩
    rw [tangentSpace_eq_ker hF hx.1, tangentSpace_eq_ker hG hx.2]
    exact (ker_sup_ker_eq_top_iff hF.2.1 hG.2.1).2 h

/-- Property. The condition is symmetric. -/
theorem symm (h : IntersectTransversallyAt S T x) : IntersectTransversallyAt T S x :=
  ⟨h.1.symm, h.2.1.imp fun _ ⟨hU, k, l, hk, hl⟩ => ⟨hU, l, k, hl, hk⟩,
    (sup_comm (tangentSpace T x) (tangentSpace S x)).trans h.2.2⟩

/-- Property. Near a point of transversal intersection the intersection is a submanifold, whose
codimension is the sum of the two codimensions. -/
theorem exists_isSubmanifold_inter [FiniteDimensional ℝ E] (h : IntersectTransversallyAt S T x)
    {k l : ℕ} (hS : IsSubmanifold k S) (hT : IsSubmanifold l T) :
    ∃ U ∈ 𝓝 x, ∃ m, m + Module.finrank ℝ E = k + l ∧ IsSubmanifold m (S ∩ T ∩ U) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨hx, c, d, F, G, hF, hG, hs⟩ := intersectTransversallyAt_iff.1 h
  have hFG : HasFDerivAt (fun y => (F y, G y)) ((fderiv ℝ F x).prod (fderiv ℝ G x)) x :=
    (hF.differentiableAt x).hasFDerivAt.prodMk (hG.differentiableAt x).hasFDerivAt
  obtain ⟨r, hr⟩ := LinearMap.exists_rightInverse_of_surjective
    ((fderiv ℝ F x).prod (fderiv ℝ G x)).toLinearMap (LinearMap.range_eq_top.2 hs)
  have hH : IsLocalDefiningSubmersion (S ∩ T) x fun y => (F y, G y) := by
    obtain ⟨-, -, U, hU, hxU, hSU⟩ := id hF
    obtain ⟨-, -, V, hV, hxV, hTV⟩ := id hG
    refine ⟨U ∩ V, hU.inter hV, ⟨hxU, hxV⟩, (hF.1.prodMk hG.1).contDiffOn, ?_,
      LinearMap.toContinuousLinearMap r, ?_⟩
    · ext y
      have h1 := Set.ext_iff.1 hSU y
      have h2 := Set.ext_iff.1 hTV y
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff, Prod.mk_eq_zero] at h1 h2 ⊢
      tauto
    · rw [hFG.fderiv]
      exact ContinuousLinearMap.ext fun w => LinearMap.congr_fun hr w
  obtain ⟨e, H, hH', hker⟩ := hH.exists_isLocalEquation
  obtain ⟨U, hU, hxU, m, hm, hmS⟩ := exists_isSubmanifold hH'
  refine ⟨U, hU.mem_nhds hxU, m, ?_, hmS⟩
  obtain ⟨c', F', hc', hF'⟩ := hS x hx.1
  obtain ⟨d', G', hd', hG'⟩ := hT x hx.2
  have h1 := hF.finrank_ker_add
  have h2 := hG.finrank_ker_add
  have h3 := hH'.finrank_ker_add
  have h4 := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ))
    (LinearMap.ker (fderiv ℝ G x : E →ₗ[ℝ] Fin d → ℝ))
  rw [(ker_sup_ker_eq_top_iff hF.2.1 hG.2.1).2 hs, finrank_top] at h4
  have h5 : LinearMap.ker (fderiv ℝ H x : E →ₗ[ℝ] Fin e → ℝ) =
      LinearMap.ker (fderiv ℝ F x : E →ₗ[ℝ] Fin c → ℝ) ⊓
        LinearMap.ker (fderiv ℝ G x : E →ₗ[ℝ] Fin d → ℝ) := by
    rw [hker, hFG.fderiv]
    exact LinearMap.ker_prod _ _
  rw [h5] at h3
  have h6 := hF.card_eq hF' hx.1
  have h7 := hG.card_eq hG' hx.2
  omega

/-- Link. In the plane: two sets are embedded curves near `x` that intersect transversally there
exactly when they are near `x` the zero sets of two smooth real functions with linearly independent
differentials at `x`. -/
theorem intersectTransversallyAt_curves_iff (hE : Module.finrank ℝ E = 2) :
    EmbeddedCurve.IsCurveAt S x ∧ EmbeddedCurve.IsCurveAt T x ∧ IntersectTransversallyAt S T x ↔
      x ∈ S ∩ T ∧ ∃ f g : E → ℝ, ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ g ∧
        (∀ᶠ y in 𝓝 x, (y ∈ S ↔ f y = 0) ∧ (y ∈ T ↔ g y = 0)) ∧
        LinearIndependent ℝ ![fderiv ℝ f x, fderiv ℝ g x] := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_pos (by omega)
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  -- a regular function as a local equation
  have key : ∀ {M : Set E} {f : E → ℝ}, ContDiff ℝ ∞ f → fderiv ℝ f x ≠ 0 →
      (∀ᶠ y in 𝓝 x, y ∈ M ↔ f y = 0) → x ∈ M →
      tangentSpace M x = LinearMap.ker (fderiv ℝ f x : E →ₗ[ℝ] ℝ) := by
    intro M f hf h0 h hx
    obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 h0
    have hv' : fderiv ℝ f x v ≠ 0 := hv
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 h
    refine tangentSpace_eq_ker_of_isLocalDefiningSubmersion ⟨U, hUo, hxU, hf.contDiffOn, ?_,
      ContinuousLinearMap.toSpanSingleton ℝ ((fderiv ℝ f x v)⁻¹ • v), ?_⟩ hx
    · ext y
      simp only [mem_inter_iff, mem_preimage, mem_singleton_iff]
      exact and_congr_left fun hy => hU y hy
    · ext
      simp [hv']
  have hind : ∀ {f g : E → ℝ}, fderiv ℝ f x ≠ 0 → fderiv ℝ g x ≠ 0 →
      (LinearMap.ker (fderiv ℝ f x : E →ₗ[ℝ] ℝ) ⊔ LinearMap.ker (fderiv ℝ g x : E →ₗ[ℝ] ℝ) = ⊤ ↔
        LinearIndependent ℝ ![fderiv ℝ f x, fderiv ℝ g x]) := by
    intro f g hf hg
    have h0 : ∀ {φ : E →L[ℝ] ℝ}, φ ≠ 0 → Function.Surjective (φ : E →ₗ[ℝ] ℝ) := fun h =>
      LinearMap.surjective fun h' => h (ContinuousLinearMap.coe_injective h')
    rw [ker_sup_ker_eq_top_iff (h0 hf) (h0 hg), LinearIndependent.pair_iff]
    refine ⟨fun h s t hst => ⟨?_, ?_⟩, fun h ⟨a, b⟩ => ?_⟩
    · obtain ⟨v, hv⟩ := h (1, 0)
      have h1 : fderiv ℝ f x v = 1 := congrArg Prod.fst hv
      have h2 : fderiv ℝ g x v = 0 := congrArg Prod.snd hv
      simpa [h1, h2] using DFunLike.congr_fun hst v
    · obtain ⟨v, hv⟩ := h (0, 1)
      have h1 : fderiv ℝ f x v = 0 := congrArg Prod.fst hv
      have h2 : fderiv ℝ g x v = 1 := congrArg Prod.snd hv
      simpa [h1, h2] using DFunLike.congr_fun hst v
    · obtain ⟨u, hu⟩ := h0 hf 1
      have hu' : fderiv ℝ f x u = 1 := hu
      obtain ⟨v, hv⟩ : ∃ v, fderiv ℝ g x v - fderiv ℝ f x v * fderiv ℝ g x u ≠ 0 := by
        by_contra! H
        exact one_ne_zero (h (-fderiv ℝ g x u) 1 (ContinuousLinearMap.ext fun v => by
          have := H v
          simp only [add_apply, smul_apply, smul_eq_mul, one_mul, zero_apply]
          linarith)).2
      refine ⟨a • u + ((b - a * fderiv ℝ g x u) / (fderiv ℝ g x v - fderiv ℝ f x v *
        fderiv ℝ g x u)) • (v - fderiv ℝ f x v • u), Prod.ext ?_ ?_⟩
      · simp [hu']
      · simp [div_mul_cancel₀ _ hv]
  rw [isCurveAt_plane_iff hE, isCurveAt_plane_iff hE]
  constructor
  · rintro ⟨⟨hS, f, hf, hf0, hfS⟩, ⟨hT, g, hg, hg0, hgT⟩, h⟩
    refine ⟨⟨hS, hT⟩, f, g, hf, hg, hfS.and hgT, (hind hf0 hg0).1 ?_⟩
    rw [← key hf hf0 hfS hS, ← key hg hg0 hgT hT]
    exact h.2.2
  · rintro ⟨⟨hS, hT⟩, f, g, hf, hg, h, hl⟩
    have hf0 : fderiv ℝ f x ≠ 0 := hl.ne_zero 0
    have hg0 : fderiv ℝ g x ≠ 0 := hl.ne_zero 1
    have h1 := (isCurveAt_plane_iff hE).2 ⟨hS, f, hf, hf0, h.mono fun _ h => h.1⟩
    have h2 := (isCurveAt_plane_iff hE).2 ⟨hT, g, hg, hg0, h.mono fun _ h => h.2⟩
    refine ⟨⟨hS, f, hf, hf0, h.mono fun _ h => h.1⟩, ⟨hT, g, hg, hg0, h.mono fun _ h => h.2⟩,
      ⟨hS, hT⟩, ?_, ?_⟩
    · obtain ⟨-, U, hU, hSU⟩ := h1
      obtain ⟨-, V, hV, hTV⟩ := h2
      obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.1 (inter_mem hU hV)
      exact ⟨W, hW.mem_nhds hxW, 1, 1,
        isSubmanifold_inter_of_subset hSU hW (hWU.trans inter_subset_left),
        isSubmanifold_inter_of_subset hTV hW (hWU.trans inter_subset_right)⟩
    · rw [key hf hf0 (h.mono fun _ h => h.1) hS, key hg hg0 (h.mono fun _ h => h.2) hT]
      exact (hind hf0 hg0).2 hl

/-- Link. Two submanifolds of a vector space that are parametrised by `ℝ^k` and `ℝ^l` intersect
transversally at all their common points exactly when the parametrisations are transverse maps. -/
theorem transverse_iff [FiniteDimensional ℝ E] {k l : ℕ} {f : (Fin k → ℝ) → E}
    {g : (Fin l → ℝ) → E} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hf' : IsEmbedding f)
    (hg' : IsEmbedding g) (hfi : ∀ u, Function.Injective (fderiv ℝ f u))
    (hgi : ∀ u, Function.Injective (fderiv ℝ g u)) :
    Manifold.Transverse 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin l → ℝ) 𝓘(ℝ, E) f g ↔
      ∀ x ∈ range f ∩ range g, IntersectTransversallyAt (range f) (range g) x := by
  -- the range of an embedded immersion is a submanifold with the expected tangent spaces
  have key : ∀ {n : ℕ} {h : (Fin n → ℝ) → E}, ContDiff ℝ ∞ h → IsEmbedding h →
      (∀ u, Function.Injective (fderiv ℝ h u)) → IsSubmanifold n (range h) ∧
        ∀ u, tangentSpace (range h) (h u) =
          LinearMap.range (fderiv ℝ h u : (Fin n → ℝ) →ₗ[ℝ] E) := by
    intro n h hh he hi
    obtain ⟨r, hr⟩ := he.injective.hasLeftInverse
    have hrc : ContinuousOn r (h '' univ) := by
      rw [image_univ, continuousOn_iff_continuous_domRestrict]
      refine (he.toHomeomorph.symm.continuous).congr fun y => ?_
      obtain ⟨_, u, rfl⟩ := y
      exact (he.toHomeomorph.symm_apply_eq.2 (Subtype.ext rfl)).trans (hr u).symm
    have hW : h '' univ = range h ∩ univ := by rw [image_univ, inter_univ]
    refine ⟨?_, fun u => tangentSpace_eq_range_fderiv_of_parametrization isOpen_univ (mem_univ u)
      hh.contDiffOn (hi u) isOpen_univ hW hrc fun a _ => hr a⟩
    rintro _ ⟨u, rfl⟩
    obtain ⟨c, F, hc, hF, -⟩ := exists_isLocalEquation_of_parametrization isOpen_univ (mem_univ u)
      hh.contDiffOn (hi u) isOpen_univ hW hrc fun a _ => hr a
    exact ⟨c, F, hc, hF⟩
  obtain ⟨hS, hSt⟩ := key hf hf' hfi
  obtain ⟨hT, hTt⟩ := key hg hg' hgi
  have hsum : ∀ a b, Function.Surjective
      (Manifold.sumDeriv 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin l → ℝ) 𝓘(ℝ, E) f g a b) ↔
        LinearMap.range (fderiv ℝ f a : (Fin k → ℝ) →ₗ[ℝ] E) ⊔
          LinearMap.range (fderiv ℝ g b : (Fin l → ℝ) →ₗ[ℝ] E) = ⊤ := by
    intro a b
    rw [← LinearMap.range_eq_top, Manifold.sumDeriv, LinearMap.range_coprod, mfderiv_eq_fderiv,
      mfderiv_eq_fderiv]
  constructor
  · rintro h _ ⟨⟨a, rfl⟩, b, hb⟩
    refine ⟨⟨⟨a, rfl⟩, b, hb⟩, ⟨univ, univ_mem, k, l, by rwa [inter_univ], by rwa [inter_univ]⟩, ?_⟩
    rw [hSt, ← hb, hTt]
    exact (hsum a b).1 (h a b hb.symm)
  · intro h a b hab
    have h1 := (h (f a) ⟨⟨a, rfl⟩, b, hab.symm⟩).2.2
    rw [hSt, hab, hTt] at h1
    exact (hsum a b).2 h1

/-- Value. Two linear subspaces intersect transversally at the origin exactly when they span the
whole space. -/
theorem intersectTransversallyAt_subspaces_iff [FiniteDimensional ℝ E] (L M : Submodule ℝ E) :
    IntersectTransversallyAt (L : Set E) M 0 ↔ L ⊔ M = ⊤ := by
  -- a linear equation of a subspace
  have key : ∀ N : Submodule ℝ E, ∃ (c : ℕ) (F : E → Fin c → ℝ), IsLocalEquation (N : Set E) 0 F ∧
      LinearMap.ker (fderiv ℝ F 0 : E →ₗ[ℝ] Fin c → ℝ) = N := by
    intro N
    let e : (E ⧸ N) ≃ₗ[ℝ] (Fin (Module.finrank ℝ (E ⧸ N)) → ℝ) :=
      LinearEquiv.ofFinrankEq _ _ (by simp)
    let φ : E →L[ℝ] (Fin (Module.finrank ℝ (E ⧸ N)) → ℝ) :=
      LinearMap.toContinuousLinearMap (e.toLinearMap.comp N.mkQ)
    have hφ : ∀ v, φ v = 0 ↔ v ∈ N := fun v => by simp [φ]
    refine ⟨_, fun v => φ v - 0, isLocalEquation_affine φ 0 (e.surjective.comp N.mkQ_surjective)
      isOpen_univ (mem_univ _) (by ext v; simp [hφ]), ?_⟩
    ext v
    rw [fderiv_clm_sub_const]
    exact hφ v
  obtain ⟨c, F, hF, hL⟩ := key L
  obtain ⟨d, G, hG, hM⟩ := key M
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  constructor
  · intro h
    rw [← hL, ← hM, ← tangentSpace_eq_ker hF L.zero_mem, ← tangentSpace_eq_ker hG M.zero_mem]
    exact h.2.2
  · intro h
    exact intersectTransversallyAt_iff.2 ⟨⟨L.zero_mem, M.zero_mem⟩, c, d, F, G, hF, hG,
      (ker_sup_ker_eq_top_iff hF.2.1 hG.2.1).1 (by rw [hL, hM, h])⟩

/-- Example. The two axes of the plane intersect transversally at the origin. -/
theorem axes : IntersectTransversallyAt {p : ℝ × ℝ | p.2 = 0} {p | p.1 = 0} 0 :=
  (intersectTransversallyAt_subspaces_iff (LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))
    (LinearMap.ker (LinearMap.fst ℝ ℝ ℝ))).2 <|
    (ker_sup_ker_eq_top_iff LinearMap.snd_surjective LinearMap.fst_surjective).2
      fun p => ⟨p.swap, rfl⟩

/-- Non-example. Two axes of space do not intersect transversally at the origin, though their
tangent lines there are different. -/
theorem not_lines : ¬ IntersectTransversallyAt {p : ℝ × ℝ × ℝ | p.2 = 0}
    {p | p.1 = 0 ∧ p.2.2 = 0} 0 := by
  let L : Submodule ℝ (ℝ × ℝ × ℝ) := LinearMap.ker (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let h : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ := LinearMap.snd ℝ ℝ ℝ ∘ₗ LinearMap.snd ℝ ℝ (ℝ × ℝ)
  let M : Submodule ℝ (ℝ × ℝ × ℝ) := LinearMap.ker (LinearMap.fst ℝ ℝ (ℝ × ℝ)) ⊓ LinearMap.ker h
  intro H
  have h1 : L ⊔ M = ⊤ := (intersectTransversallyAt_subspaces_iff L M).1 H
  have h2 : L ⊔ M ≤ LinearMap.ker h := sup_le (fun p hp => congrArg Prod.snd hp) inf_le_right
  exact one_ne_zero (α := ℝ) (h2 (h1 ▸ Submodule.mem_top : ((0, 0, 1) : ℝ × ℝ × ℝ) ∈ L ⊔ M))

/-- Non-example. The first axis of the plane and a parabola that touches it do not intersect
transversally. -/
theorem not_parabola :
    ¬ IntersectTransversallyAt {p : ℝ × ℝ | p.2 = 0} {p | p.2 = p.1 ^ 2} 0 := by
  intro H
  have key : ∀ a : ℝ, tangentSpace {p : ℝ × ℝ | p.2 = a * p.1 ^ 2} 0 ≤
      LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
    intro a v hv
    have hd : HasFDerivAt (fun p : ℝ × ℝ => p.2 - a * p.1 ^ 2)
        (ContinuousLinearMap.snd ℝ ℝ ℝ) 0 := by
      have h1 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).sub
        (((hasFDerivAt_fst (𝕜 := ℝ) (p := (0 : ℝ × ℝ))).pow 2).const_mul a)
      exact h1.congr_fderiv (by simp)
    have hF : IsLocalDefiningSubmersion {p : ℝ × ℝ | p.2 = a * p.1 ^ 2} 0
        fun p => p.2 - a * p.1 ^ 2 :=
      ⟨univ, isOpen_univ, mem_univ _, by fun_prop, by ext p; simp [sub_eq_zero],
        ContinuousLinearMap.inr ℝ ℝ ℝ, by rw [hd.fderiv]; ext; simp⟩
    have h2 := tangentSpace_le_ker_of_isLocalDefiningSubmersion hF hv
    rwa [hd.fderiv] at h2
  have h1 : LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) = ⊤ := top_le_iff.1 <| H.2.2 ▸
    sup_le (by simpa using key 0) (by simpa using key 1)
  exact one_ne_zero (α := ℝ) (h1 ▸ Submodule.mem_top :
    ((0, 1) : ℝ × ℝ) ∈ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ))

/-- Non-example. The graph of the absolute value and the second axis do not intersect transversally
at the corner, where the graph is no submanifold. -/
theorem not_corner :
    ¬ IntersectTransversallyAt {p : ℝ × ℝ | p.2 = |p.1|} {p | p.1 = 0} 0 := by
  intro H
  obtain ⟨-, c, -, F, -, hF, -⟩ := intersectTransversallyAt_iff.1 H
  have hF0 := fderiv_eq_zero_of_corner hF
  -- so there is no equation, and the graph would be a neighbourhood of the corner
  have hc : IsEmpty (Fin c) := by
    refine ⟨fun i => ?_⟩
    obtain ⟨v, hv⟩ := hF.2.1 fun _ => 1
    rw [hF0] at hv
    exact zero_ne_one (congrFun hv i)
  obtain ⟨-, -, U, hU, h0U, hSU⟩ := hF
  have h3 : ∀ᶠ t : ℝ in 𝓝 0, ((0, t) : ℝ × ℝ) ∈ U :=
    (Continuous.prodMk_right (0 : ℝ)).continuousAt.eventually (hU.mem_nhds h0U)
  obtain ⟨t, ht, ht0⟩ := ((h3.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h4 : ((0, t) : ℝ × ℝ) ∈ {p : ℝ × ℝ | p.2 = |p.1|} ∩ U := by
    rw [hSU]
    exact ⟨Subsingleton.elim _ _, ht⟩
  have h5 : t = |(0 : ℝ)| := h4.1
  rw [abs_zero] at h5
  exact ht0.ne' h5

end Published2.SubmanifoldSanity
