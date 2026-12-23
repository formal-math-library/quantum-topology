/-
Homeomorphisms that fix a cut system, read on the free homotopy classes of its curves.
-/
import Canon.Bridge.Proofs.Surface.MappingClassPresentation.Isotopy
import Canon.Lemmas.FundamentalGroup.FreeLoopBased
import Canon.Lemmas.Surface.SmoothIsotopyHomotopy
import Canon.Lemmas.Topology.FiniteUnionComponents
import Canon.Other.Proofs.Lemmas.Manifold.Surface.IsotopicDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Germs
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGenus
import Canon.Surface.CutSystem.Action
import Canon.Surface.CutSystem.Action.Proofs.CurveHomotopy
import Canon.Surface.CutSystem.Action.Proofs.Homotopic
import Canon.Surface.CutSystem.Action.Proofs.Smoothing

/-!
# Cut systems fixed by homeomorphisms

A homeomorphism that carries each curve of a cut system to a curve freely homotopic to one of
them, in either direction, fixes the cut system. Conversely a homeomorphism fixing the cut system
is isotopic to one that carries the union of the curves into itself and fixes a given point off
them.

## Main results

* `Surface.CutSystem.smul_eq_self_of_forall_loopHomotopic`
* `Surface.CutSystem.exists_isotopy_mapsTo`
* `Surface.CutSystem.exists_smooth_notMem`
-/

open Set Function
open scoped Manifold ContDiff Topology unitInterval

noncomputable section

namespace Surface

variable {S : Type*} [TopologicalSpace S] [T2Space S] [CompactSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S]

omit [CompactSpace S] in
/-- Isotopic homeomorphisms have one mapping class. -/
theorem HomeoMod.mk_eq_mk_of_family {o : Manifold.Orientation (𝓡 2) S}
    {f f' : homeoGroup o (∅ : Set S)} {G : I → S ≃ₜ S}
    (hG : Continuous fun q : I × S => G q.1 q.2) (h0 : G 0 = Homeomorph.refl S)
    (h1 : ∀ z, G 1 ((f : S ≃ₜ S) z) = (f' : S ≃ₜ S) z) :
    (QuotientGroup.mk f : HomeoMod o (∅ : Set S)) = QuotientGroup.mk f' := by
  refine HomeoMod.mk_eq_mk_iff.2 (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun q => G q.1 ((f : S ≃ₜ S) q.2), hG.comp (continuous_fst.prodMk
      ((f : S ≃ₜ S).continuous.comp continuous_snd))⟩, fun z => ?_, h1, fun t => ?_⟩)
  · show G 0 ((f : S ≃ₜ S) z) = (f : S ≃ₜ S) z
    rw [h0]
    rfl
  · have h : G t ∈ homeoGroup o (∅ : Set S) := mem_homeoGroup_empty <| by
      simpa using Manifold.Orientation.homeomorphPreserves_of_family (o := o)
        (F := fun s => G (s * t))
        (hG.comp (((continuous_fst).mul continuous_const).prodMk continuous_snd))
        (by simp [h0]; rfl)
    exact ⟨G t * f, mul_mem h f.2, fun z => rfl⟩

namespace CutSystem

variable {g : ℕ}

/-- A smooth closed curve freely homotopic, in either direction, to a curve of a cut system is
isotopic to it. -/
theorem isotopicWithCompactSupport_of_loopHomotopic (o : Manifold.Orientation (𝓡 2) S) {n : ℕ}
    {x : Fin n → Canon.SimpleClosedCurve (𝓡 2) S} (hx : Canon.IsCutSystem x) (i : Fin n)
    {y : Canon.SimpleClosedCurve (𝓡 2) S} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h : LoopHomotopic (x i).toFun fun s => y.toFun (ε * s)) :
    IsotopicWithCompactSupport (x i).range y.range := by
  have hdense : Dense (⋃ j, (x j).range)ᶜ := dense_compl_iUnion_range (by simp)
    (fun j => (x j).contMDiff_toFun) fun j => (x j).periodic
  have hx1 : Canon.IsCutSystem fun _ : Fin 1 => x i := by
    refine ⟨Subsingleton.pairwise, hx.2.subset_closure ?_ (hdense.closure_eq ▸ subset_univ _)⟩
    rw [iUnion_const]
    exact compl_subset_compl.2 (subset_iUnion (fun j => (x j).range) i)
  obtain ⟨F, hF, h0, h1⟩ := exists_isotopy_image_iUnion_eq o hx1
    (y := fun _ : Fin 1 => y) Subsingleton.pairwise (ε := fun _ => ε) (fun _ => hε) fun _ => h
  rw [iUnion_const, iUnion_const] at h1
  exact h1 ▸ IsotopicWithCompactSupport.of_family F hF h0 isCompact_univ
    (fun _ z hz => absurd trivial hz) _

omit [T2Space S] [CompactSpace S] [IsManifold (𝓡 2) ∞ S] in
/-- The classes of the curves of a cut system are pairwise different. -/
theorem injective_mk {v : CutSystem S g} {x : Fin g → Canon.SimpleClosedCurve (𝓡 2) S}
    {hx : ∀ i, IsSimpleClosedCurve (x i).range}
    (hv : v.curves = Set.range fun i => CurveClass.mk (x i).range (hx i)) :
    Injective fun i => CurveClass.mk (x i).range (hx i) := by
  classical
  have hn := v.ncard_curves
  rw [hv, ← image_univ, ← Finset.coe_univ, ← Finset.coe_image, ncard_coe_finset] at hn
  have := Finset.card_image_iff.1 (hn.trans (Finset.card_fin g).symm)
  rwa [Finset.coe_univ, injOn_univ] at this

/-- A homeomorphism that carries each curve of a cut system to a curve freely homotopic, in one
direction or the other, to one of them fixes the cut system. -/
theorem smul_eq_self_of_forall_loopHomotopic (o : Manifold.Orientation (𝓡 2) S) (f : S ≃ₜ S)
    {v : CutSystem S g} {x : Fin g → Canon.SimpleClosedCurve (𝓡 2) S}
    {hx : ∀ i, IsSimpleClosedCurve (x i).range} (hxc : Canon.IsCutSystem x)
    (hv : v.curves = Set.range fun i => CurveClass.mk (x i).range (hx i))
    (h : ∀ i, ∃ (j : Fin g) (ε : ℝ), (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic (fun t => f ((x i).toFun t)) fun s => (x j).toFun (ε * s)) : f • v = v := by
  obtain ⟨Φ, G, hG, h0, h1⟩ := exists_diffeomorph_isotopy f
  refine CutSystem.ext (eq_of_subset_of_ncard_le ?_ ?_ v.finite_curves)
  · show CurveClass.map f '' v.curves ⊆ v.curves
    rw [hv]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, ε, hε, hij⟩ := h i
    refine ⟨j, CurveClass.mk_eq_mk_iff.2 (IsotopicWithCompactSupport.symm ?_)⟩
    have hmove : IsotopicWithCompactSupport (f '' (x i).range) ((x i).mapDiffeomorph Φ).range := by
      rw [Canon.SimpleClosedCurve.range_mapDiffeomorph,
        show (Φ : S → S) = G 1 ∘ f from funext fun z => (h1 z).symm, image_comp]
      exact IsotopicWithCompactSupport.of_family G hG h0 isCompact_univ
        (fun _ z hz => absurd trivial hz) _
    refine hmove.trans (isotopicWithCompactSupport_of_loopHomotopic o
      (Canon.IsCutSystem.mapDiffeomorph hxc Φ) i hε (LoopHomotopic.trans (LoopHomotopic.symm ?_)
        hij))
    have := LoopHomotopic.of_family hG h0 (γ := fun t => f ((x i).toFun t))
      (f.continuous.comp (x i).contMDiff_toFun.continuous) fun t => congrArg f ((x i).periodic t)
    simp only [h1] at this
    exact this
  · rw [v.ncard_curves, (f • v).ncard_curves]

/-- A homeomorphism fixing a cut system is carried by an isotopy to one that fixes a given point
off the curves and carries each curve into a curve. -/
theorem exists_isotopy_mapsTo (o : Manifold.Orientation (𝓡 2) S) (f : S ≃ₜ S)
    {v : CutSystem S g} {x : Fin g → Canon.SimpleClosedCurve (𝓡 2) S}
    {hx : ∀ i, IsSimpleClosedCurve (x i).range} (hxc : Canon.IsCutSystem x)
    (hv : v.curves = Set.range fun i => CurveClass.mk (x i).range (hx i)) (hf : f • v = v)
    {p : S} (hp : p ∉ ⋃ i, (x i).range) :
    ∃ G : I → S ≃ₜ S, Continuous (fun q : I × S => G q.1 q.2) ∧ G 0 = Homeomorph.refl S ∧
      G 1 (f p) = p ∧ ∀ i, ∃ j, G 1 '' (f '' (x i).range) ⊆ (x j).range := by
  obtain ⟨Φ, A, hA, hA0, hA1⟩ := exists_diffeomorph_isotopy f
  -- each curve goes to a curve
  have hτ : ∀ i, ∃ j, CurveClass.map f (CurveClass.mk (x i).range (hx i)) =
      CurveClass.mk (x j).range (hx j) := fun i => by
    have hmem : CurveClass.map f (CurveClass.mk (x i).range (hx i)) ∈ (f • v).curves :=
      mem_image_of_mem _ (hv ▸ mem_range_self i)
    rw [hf, hv] at hmem
    exact hmem.imp fun j hj => hj.symm
  choose τ hτ using hτ
  have hτi : Injective τ := fun i k hik => injective_mk hv
    (CurveClass.map_injective f ((hτ i).trans (hik ▸ (hτ k).symm)))
  have hτs : Surjective τ := Finite.injective_iff_surjective.1 hτi
  have hdir : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      LoopHomotopic ((x i).mapDiffeomorph Φ).toFun fun s => (x (τ i)).toFun (ε * s) := by
    intro i
    have h1 : IsotopicWithCompactSupport ((x i).mapDiffeomorph Φ).range (x (τ i)).range := by
      rw [Canon.SimpleClosedCurve.range_mapDiffeomorph,
        show (Φ : S → S) = A 1 ∘ f from funext fun z => (hA1 z).symm, image_comp]
      exact (IsotopicWithCompactSupport.of_family A hA hA0 isCompact_univ
        (fun _ z hz => absurd trivial hz) _).symm.trans (CurveClass.mk_eq_mk_iff.1 (hτ i))
    obtain ⟨F, hF, hF0, -, hF1⟩ := h1
    set α := fun t => F 1 (((x i).mapDiffeomorph Φ).toFun t)
    obtain ⟨ε, hε, hαε⟩ := LoopHomotopic.of_range_subset_range
      (α := α) (β := (x (τ i)).toFun)
      ((F 1).continuous.comp ((x i).mapDiffeomorph Φ).contMDiff_toFun.continuous)
      (fun t => congrArg (F 1) (((x i).mapDiffeomorph Φ).periodic t))
      (fun t t' h => ((x i).mapDiffeomorph Φ).injective_mod t t' ((F 1).injective h))
      (x (τ i)).contMDiff_toFun.continuous (x (τ i)).periodic (x (τ i)).injective_mod
      (by
        rintro _ ⟨t, rfl⟩
        exact hF1.subset (mem_image_of_mem _ (mem_range_self t)))
    exact ⟨ε, hε, (LoopHomotopic.of_family hF hF0
      ((x i).mapDiffeomorph Φ).contMDiff_toFun.continuous
      ((x i).mapDiffeomorph Φ).periodic).trans hαε⟩
  choose ε hε hdir using hdir
  obtain ⟨B, hB, hB0, hB1⟩ := exists_isotopy_image_iUnion_eq o
    (Canon.IsCutSystem.mapDiffeomorph hxc Φ) (y := fun i => x (τ i))
    (fun i j hij => hxc.1 (hτi.ne hij)) hε hdir
  set K := ⋃ i, (x i).range with hK
  have hBK : ∀ i t, B 1 (Φ ((x i).toFun t)) ∈ K := fun i t => by
    have hz : B 1 (Φ ((x i).toFun t)) ∈ ⋃ k, (x (τ k)).range :=
      hB1.subset (mem_image_of_mem _ (mem_iUnion.2 ⟨i, t, rfl⟩))
    obtain ⟨k, hk⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨τ k, hk⟩
  have hq : B 1 (Φ p) ∈ Kᶜ := by
    intro hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 hz
    obtain ⟨i, rfl⟩ := hτs j
    have hmem : B 1 (Φ p) ∈ ⋃ k, (x (τ k)).range := mem_iUnion.2 ⟨i, hj⟩
    rw [← hB1] at hmem
    obtain ⟨w, hw, hwe⟩ := hmem
    obtain ⟨k, hk⟩ := mem_iUnion.1 hw
    rw [Canon.SimpleClosedCurve.range_mapDiffeomorph] at hk
    obtain ⟨u, hu, rfl⟩ := hk
    exact hp (Φ.injective ((B 1).injective hwe) ▸ mem_iUnion.2 ⟨k, hu⟩)
  have hcl : ∀ j, IsClosed (x j).range := fun j =>
    ((x j).periodic.compact_of_continuous one_ne_zero (x j).contMDiff_toFun.continuous).isClosed
  obtain ⟨_, ⟨Ψ, hΨ, -, hΨ0, rfl, L, -, hLK, hL⟩, hpush⟩ :=
    Canon.exists_isIsotopicToIdIn_apply_eq (n := 2) (isClosed_iUnion_of_finite hcl).isOpen_compl
      hxc.2.isPreconnected hq hp
  refine ⟨fun t => (A t).trans ((B t).trans (Ψ t).toHomeomorph), ?_, Homeomorph.ext fun z => ?_,
    ?_, fun i => ?_⟩
  · exact hΨ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (hB.comp (continuous_fst.prodMk hA)))
  · show Ψ ((0 : I) : ℝ) (B 0 (A 0 z)) = z
    rw [hA0, hB0, Set.Icc.coe_zero, hΨ0]
    rfl
  · show Ψ ((1 : I) : ℝ) (B 1 (A 1 (f p))) = p
    rw [hA1, Set.Icc.coe_one]
    exact hpush
  · have hsub : ∀ t, Ψ ((1 : I) : ℝ) (B 1 (A 1 (f ((x i).toFun t)))) = B 1 (Φ ((x i).toFun t)) :=
      fun t => by
        rw [hA1]
        exact hL _ _ fun hmem => hLK hmem (hBK i t)
    have himg : ((A 1).trans ((B 1).trans (Ψ ((1 : I) : ℝ)).toHomeomorph)) '' (f '' (x i).range) =
        Set.range fun t => B 1 (Φ ((x i).toFun t)) := by
      rw [Canon.SimpleClosedCurve.range, ← range_comp, ← range_comp]
      exact congrArg _ (funext hsub)
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hBK i 0)
    refine ⟨j, himg ▸ ?_⟩
    exact (isPreconnected_range (((B 1).continuous.comp Φ.contMDiff.continuous).comp
      (x i).contMDiff_toFun.continuous)).subset_of_subset_iUnion_of_pairwise_disjoint hcl
      (fun a b hab => hxc.1 hab) (range_subset_iff.2 (hBK i)) ⟨_, mem_range_self 0, hj⟩

/-- A cut system has smooth curves off any given point. -/
theorem exists_smooth_notMem [PreconnectedSpace S] (v : CutSystem S g) (p : S) :
    ∃ (x : Fin g → Canon.SimpleClosedCurve (𝓡 2) S)
      (hx : ∀ i, IsSimpleClosedCurve (x i).range), Canon.IsCutSystem x ∧
        v.curves = Set.range (fun i => CurveClass.mk (x i).range (hx i)) ∧
        p ∉ ⋃ i, (x i).range := by
  obtain ⟨x, hx, hxc, hv⟩ := v.exists_smooth
  obtain ⟨p₀, hp₀⟩ := hxc.2.nonempty
  obtain ⟨_, ⟨Ψ, hΨ, -, hΨ0, rfl, -⟩, hpush⟩ :=
    Canon.exists_isIsotopicToIdIn_apply_eq (n := 2) isOpen_univ isPreconnected_univ (mem_univ p₀)
      (mem_univ p)
  have hr : ∀ i, ((x i).mapDiffeomorph (Ψ 1)).range = (Ψ 1).toHomeomorph '' (x i).range :=
    fun i => Canon.SimpleClosedCurve.range_mapDiffeomorph _ _
  refine ⟨fun i => (x i).mapDiffeomorph (Ψ 1),
    fun i => hr i ▸ (hx i).image (Ψ 1).toHomeomorph.isEmbedding,
    Canon.IsCutSystem.mapDiffeomorph hxc (Ψ 1),
    hv.trans (congrArg _ (funext fun i => CurveClass.mk_eq_mk_iff.2 ?_)), fun hmem => ?_⟩
  · rw [hr i]
    exact IsotopicWithCompactSupport.of_family (fun t : I => (Ψ t).toHomeomorph)
      (hΨ.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (Homeomorph.ext fun z => (congrArg (fun s => Ψ s z) Set.Icc.coe_zero).trans (hΨ0 z))
      isCompact_univ (fun _ z hz => absurd trivial hz) _
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hmem
    rw [hr i] at hi
    obtain ⟨z, hz, hzp⟩ := hi
    exact hp₀ (mem_iUnion.2 ⟨i, (Ψ 1).injective (hzp.trans hpush.symm) ▸ hz⟩)

end CutSystem

end Surface
