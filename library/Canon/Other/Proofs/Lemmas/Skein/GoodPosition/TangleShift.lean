import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.LevelShift
import Canon.Other.Proofs.Lemmas.Skein.GoodPosition.AdmissibleStep
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap

/-!
# Tangles moved by shifts of levels

The diffeomorphism of the surface given by shifts of the levels of disjoint bands moves a tangle
that is admissible at some levels to one admissible at the shifted levels, and admissible steps to
admissible steps. Two shifts that agree at the levels give moved tangles that differ by a step.
-/

noncomputable section

open Set Filter Bundle Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {ι : Type*} [Finite ι] {b : ι → LevelBand F} {n m : ℕ}

/-- The strands of an image tangle. -/
lemma StatedTangle.strands_map {F' : Type*} [TopologicalSpace F']
    [ChartedSpace (EuclideanHalfSpace 2) F'] [IsManifold (𝓡∂ 2) ∞ F'] (α : StatedTangle F)
    (ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F') (c : Fin α.numLoops ⊕ Fin α.numArcs) (s : ℝ) :
    (α.map ψ).strands c s = framedMap ψ (α.strands c s) := by
  cases c <;> rfl

/-- The composite of two shifts. -/
def LevelShift.comp (τ σ : LevelShift) : LevelShift where
  toFun := τ.toFun ∘ σ.toFun
  lower := min σ.lower τ.lower
  upper := max σ.upper τ.upper
  contDiff := τ.contDiff.comp σ.contDiff
  deriv_pos x := by
    rw [deriv_comp x ((τ.contDiff.differentiable (by simp)) _)
      ((σ.contDiff.differentiable (by simp)) _)]
    exact mul_pos (τ.deriv_pos _) (σ.deriv_pos _)
  eq_self x hx := by
    have hσ := σ.eq_self x fun h => hx ⟨(min_le_left _ _).trans h.1, h.2.trans (le_max_left _ _)⟩
    rw [Function.comp_apply, hσ,
      τ.eq_self x fun h => hx ⟨(min_le_right _ _).trans h.1, h.2.trans (le_max_right _ _)⟩]

variable (hb : Pairwise (Disjoint on fun e => (b e).range))
include hb

/-- The strands moved by shifts of the levels. -/
def shiftStrands (σ : ι → LevelShift) (γ : Strands F n m) : Strands F n m :=
  fun c s => framedMap (bandsDiffeomorph hb σ) (γ c s)

/-- Moved strands form a tangle. -/
lemma IsTangle.shift {γ : Strands F n m} (hT : IsTangle γ) (σ : ι → LevelShift) :
    IsTangle (shiftStrands hb σ γ) :=
  isTangleBand_map (bandsDiffeomorph hb σ) hT

/-- The coordinates of a moved framed point over a band. -/
lemma coords_framedMap (σ : ι → LevelShift) {e : ι} {p : FramedPoint F}
    (hp : p.proj.1 ∈ (b e).range) :
    (b e).coords (framedMap (bandsDiffeomorph hb σ) p) =
      (((σ e).toFun ((b e).coords p).1.1, ((b e).coords p).1.2),
        (deriv (σ e).toFun ((b e).coords p).1.1 * ((b e).coords p).2.1, ((b e).coords p).2.2)) := by
  set ψ := bandsDiffeomorph hb σ
  set h : ℝ × ℂ → ℝ × ℂ := fun q => ((σ e).toFun q.1, q.2)
  have hh : ∀ q : ℝ × ℂ, HasFDerivAt h ((deriv (σ e).toFun q.1 • ContinuousLinearMap.fst ℝ ℝ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)) q := fun q =>
    (((σ e).contDiff.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q hasFDerivAt_fst
      ).prodMk hasFDerivAt_snd
  have hc : thickMap ψ ∘ (b e).thick = (b e).thick ∘ h := funext fun q =>
    Prod.ext (bandsMap_toFun hb (fun e => (σ e).toFun) e (q.1, q.2.re)) rfl
  conv_lhs => rw [← (b e).point_coords hp]
  set c := (b e).coords p
  have e₁ : framedMap ψ ((b e).point c) =
      (b e).point (h c.1, fderiv ℝ h c.1 c.2) := by
    have ha := (b e).contMDiff_thick.mdifferentiable (by simp)
    have hψ : MDifferentiable thickeningModel thickeningModel (thickMap ψ) :=
      (contMDiff_thickMap ψ).mdifferentiable (by simp)
    have hd : MDifferentiable 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) h := fun q =>
      (hh q).differentiableAt.mdifferentiableAt
    calc framedMap ψ ((b e).point c)
        = tangentMap 𝓘(ℝ, ℝ × ℂ) thickeningModel (thickMap ψ ∘ (b e).thick) ⟨c.1, c.2⟩ :=
          (congrFun (tangentMap_comp hψ ha) _).symm
      _ = tangentMap 𝓘(ℝ, ℝ × ℂ) thickeningModel ((b e).thick ∘ h) ⟨c.1, c.2⟩ := by rw [hc]
      _ = _ := by
          rw [tangentMap_comp ha hd]
          exact congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) thickeningModel (b e).thick)
            (by simp only [tangentMap, mfderiv_eq_fderiv]; rfl)
  rw [e₁, (b e).coords_point, (hh c.1).fderiv]
  simp [h]

omit [IsManifold (𝓡∂ 2) ∞ F] [Finite ι] in
/-- A moved point lies on a band exactly when the point does. -/
lemma bandsMap_mem_range_iff (g : ι → ℝ → ℝ) {e : ι} {x : F} :
    bandsMap b g x ∈ (b e).range ↔ x ∈ (b e).range := by
  by_cases h : ∃ e', x ∈ (b e').range
  · obtain ⟨e', q, rfl⟩ := h
    rw [bandsMap_toFun hb]
    by_cases he : e' = e
    · subst he
      exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
    · exact iff_of_false ((hb he).notMem_of_mem_left ⟨_, rfl⟩)
        ((hb he).notMem_of_mem_left ⟨_, rfl⟩)
  · rw [bandsMap_of_notMem g (not_exists.1 h)]

/-- A moved point lies on the shifted line exactly when the point lies on the line. -/
lemma framedMap_mem_strip_iff (σ : ι → LevelShift) {e : ι} {r : ℝ} {p : FramedPoint F} :
    (framedMap (bandsDiffeomorph hb σ) p).proj.1 ∈ (b e).strip ((σ e).toFun r) ((σ e).toFun r) ↔
      p.proj.1 ∈ (b e).strip r r := by
  show bandsMap b (fun e => (σ e).toFun) p.proj.1 ∈ (b e).strip _ _ ↔ _
  simp only [LevelBand.mem_strip, bandsMap_mem_range_iff hb, and_congr_right_iff]
  rintro ⟨q, hq⟩
  rw [← hq, bandsMap_toFun hb, LevelBand.level_toFun, LevelBand.level_toFun, Icc_self, Icc_self]
  exact (σ e).strictMono.injective.eq_iff

/-- An admissible tangle moves to one admissible at the shifted levels. -/
theorem IsAdmissibleAt.shift (σ : ι → LevelShift) {e : ι} {r : ℝ} {γ : Strands F n m}
    (hT : IsTangle γ) (h : IsAdmissibleAt (b e) r γ) :
    IsAdmissibleAt (b e) ((σ e).toFun r) (shiftStrands hb σ γ) := by
  have hm : ∀ {c s}, (shiftStrands hb σ γ c s).proj.1 ∈
      (b e).strip ((σ e).toFun r) ((σ e).toFun r) → (γ c s).proj.1 ∈ (b e).strip r r :=
    (framedMap_mem_strip_iff hb σ).1
  refine ⟨fun c s hs hs' => ?_, fun c s hs hs' => ?_,
    fun c c' s hs s' hs' h₁ h₂ heq => h.heights c c' s hs s' hs' (hm h₁) (hm h₂) heq⟩
  · have hr := (b e).strip_subset_range _ _ (hm hs')
    have hin := hT.mem_innerTimes hs ((b e).isInteriorPoint hr)
    have hd := (b e).contDiffAt_coords_comp (hT.contMDiffAt hin) hr
    have hev : (fun u => ((b e).coords (shiftStrands hb σ γ c u)).1) =ᶠ[𝓝 s]
        fun u => ((σ e).toFun ((b e).coords (γ c u)).1.1, ((b e).coords (γ c u)).1.2) := by
      filter_upwards [(continuous_fst.continuousAt.comp
        (contMDiffAt_proj_comp (hT.contMDiffAt hin)).continuousAt).eventually_mem
          ((b e).isOpen_range.mem_nhds hr)] with u hu
      exact congrArg Prod.fst (coords_framedMap hb σ hu)
    have hX : HasDerivAt (fun u => ((b e).coords (γ c u)).1)
        (coordVelocity (b e) (γ c) s) s := (hd.fst.differentiableAt (by simp)).hasDerivAt
    have hY : HasDerivAt (fun u => ((b e).coords (shiftStrands hb σ γ c u)).1)
        (deriv (σ e).toFun ((b e).coords (γ c s)).1.1 * (coordVelocity (b e) (γ c) s).1,
          (coordVelocity (b e) (γ c) s).2) s :=
      HasDerivAt.congr_of_eventuallyEq (((((σ e).contDiff.differentiable (by simp))
        _).hasDerivAt.comp s ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s
          hX)).prodMk ((ContinuousLinearMap.snd ℝ ℝ ℂ).hasFDerivAt.comp_hasDerivAt s hX)) hev
    show (deriv (fun u => ((b e).coords (shiftStrands hb σ γ c u)).1) s).1 ≠ 0
    rw [hY.deriv]
    exact mul_ne_zero ((σ e).deriv_pos _).ne' (h.transverse c s hs (hm hs'))
  · obtain ⟨a, ha, hv⟩ := h.upright c s hs (hm hs')
    refine ⟨a, ha, ?_⟩
    rw [shiftStrands, vector_framedMap, hv]
    exact Prod.ext (map_zero _) rfl

/-- An admissible tangle moves to one admissible at the vector of shifted levels. -/
lemma IsAdmissible.shift (σ : ι → LevelShift) {r : ι → ℝ} {γ : Strands F n m}
    (hT : IsTangle γ) (h : IsAdmissible b r γ) :
    IsAdmissible b (fun e => (σ e).toFun (r e)) (shiftStrands hb σ γ) :=
  fun e => (h e).shift hb σ hT

/-- The moved image of a tangle is admissible at the shifted levels. -/
lemma isAdmissible_map (σ : ι → LevelShift) {r : ι → ℝ} {α : StatedTangle F}
    (h : IsAdmissible b r α.strands) :
    IsAdmissible b (fun e => (σ e).toFun (r e)) (α.map (bandsDiffeomorph hb σ)).strands := by
  have he : (α.map (bandsDiffeomorph hb σ)).strands = shiftStrands hb σ α.strands :=
    funext fun c => funext fun s => α.strands_map _ c s
  rw [he]
  exact h.shift hb σ α.isTangle_strands

omit [Finite ι] in
/-- A point outside the strips of moved levels keeps its framing. -/
lemma framedMap_eq_self [Finite ι] (σ : ι → LevelShift) {p : FramedPoint F}
    (hp : ∀ e, p.proj.1 ∉ (b e).strip (σ e).lower (σ e).upper) :
    framedMap (bandsDiffeomorph hb σ) p = p := by
  have hev : thickMap (bandsDiffeomorph hb σ) =ᶠ[𝓝 p.proj] id := by
    filter_upwards [continuous_fst.continuousAt.eventually (eventually_all.2 fun e =>
      ((b e).isClosed_strip (σ e).lower (σ e).upper).isOpen_compl.mem_nhds (hp e))] with z hz
    exact Prod.ext (bandsMap_eq_self hb (fun e => (σ e).eq_self) hz) rfl
  rw [framedMap, tangentMap, hev.mfderiv_eq, hev.self_of_nhds, mfderiv_id]
  rfl

/-- A smooth family of shifts moves a smooth family of framed points to a smooth family. -/
theorem contMDiffOn_framedMap_shift {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {σ : X → ι → LevelShift} (hσ : ∀ e, ContDiff ℝ ∞ fun p : X × ℝ => (σ p.1 e).toFun p.2)
    {A B : ι → ℝ} (hA : ∀ x e, (σ x e).lower = A e) (hB : ∀ x e, (σ x e).upper = B e)
    {O : Set (X × ℝ)} {G : X × ℝ → FramedPoint F}
    (hG : ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞ G O) :
    ContMDiffOn 𝓘(ℝ, X × ℝ) thickeningModel.tangent ∞
      (fun q => framedMap (bandsDiffeomorph hb (σ q.1)) (G q)) O := by
  intro z hz
  have hp : ContinuousWithinAt (fun q => (G q).proj.1) O z :=
    (continuous_fst.comp (FiberBundle.continuous_proj _ _)).continuousAt.comp_continuousWithinAt
      (hG z hz).continuousWithinAt
  by_cases h : ∃ e, (G z).proj.1 ∈ (b e).range
  · obtain ⟨e, he⟩ := h
    have hd : ContMDiffWithinAt 𝓘(ℝ, X × ℝ) 𝓘(ℝ, (ℝ × ℂ) × (ℝ × ℂ)) ∞
        (fun q => (b e).coords (G q)) O z :=
      ((b e).contMDiffAt_coords he).comp_contMDiffWithinAt z (hG z hz)
    have hσ' : ContDiff ℝ ∞ fun p : X × ℝ => deriv (σ p.1 e).toFun p.2 := by
      have he : (fun p : X × ℝ => deriv (σ p.1 e).toFun p.2) =
          fun p => fderiv ℝ (fun p : X × ℝ => (σ p.1 e).toFun p.2) p (0, 1) := funext fun p =>
        (((hσ e).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt
          (f := fun u => (p.1, u)) p.2 (hasDerivAt_slice p.1 p.2)).deriv
      rw [he]
      exact ((hσ e).fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const
    have hΘ : ContDiff ℝ ∞ fun p : X × ((ℝ × ℂ) × (ℝ × ℂ)) =>
        (((σ p.1 e).toFun p.2.1.1, p.2.1.2), (deriv (σ p.1 e).toFun p.2.1.1 * p.2.2.1, p.2.2.2)) :=
      (((hσ e).comp (contDiff_fst.prodMk contDiff_snd.fst.fst)).prodMk contDiff_snd.fst.snd).prodMk
        (((hσ'.comp (contDiff_fst.prodMk contDiff_snd.fst.fst)).mul contDiff_snd.snd.fst).prodMk
          contDiff_snd.snd.snd)
    refine (((b e).contMDiff_point.contMDiffAt).comp_contMDiffWithinAt z
      (hΘ.contMDiff.contMDiffAt.comp_contMDiffWithinAt z
        ((contDiff_fst (E := X) (F := ℝ)).contMDiff.contMDiffAt
          |>.contMDiffWithinAt.prodMk_space hd))).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hp.eventually_mem ((b e).isOpen_range.mem_nhds he)] with q hq
      refine ((b e).point_coords ?_).symm.trans (congrArg (b e).point (coords_framedMap hb _ hq))
      exact (bandsMap_mem_range_iff hb fun e => (σ q.1 e).toFun).2 hq
    · refine ((b e).point_coords ?_).symm.trans (congrArg (b e).point (coords_framedMap hb _ he))
      exact (bandsMap_mem_range_iff hb fun e => (σ z.1 e).toFun).2 he
  · rw [not_exists] at h
    have hout : ∀ e, (G z).proj.1 ∉ (b e).strip (A e) (B e) := fun e he =>
      h e ((b e).strip_subset_range _ _ he)
    refine (hG z hz).congr_of_eventuallyEq ?_ (framedMap_eq_self hb _ fun e => ?_)
    · filter_upwards [hp.eventually (eventually_all.2 fun e =>
        ((b e).isClosed_strip (A e) (B e)).isOpen_compl.mem_nhds (hout e))] with q hq
      exact framedMap_eq_self hb _ fun e => by rw [hA, hB]; exact hq e
    · simpa [hA, hB] using hout e

/-- Moving by two successive shifts is moving by their composite. -/
lemma framedMap_comp (τ σ : ι → LevelShift) (p : FramedPoint F) :
    framedMap (bandsDiffeomorph hb τ) (framedMap (bandsDiffeomorph hb σ) p) =
      framedMap (bandsDiffeomorph hb fun e => (τ e).comp (σ e)) p := by
  have hc : thickMap (bandsDiffeomorph hb τ) ∘ thickMap (bandsDiffeomorph hb σ) =
      thickMap (bandsDiffeomorph hb fun e => (τ e).comp (σ e)) := funext fun z => by
    refine Prod.ext ?_ rfl
    show bandsMap b (fun e => (τ e).toFun) (bandsMap b (fun e => (σ e).toFun) z.1) =
      bandsMap b (fun e => ((τ e).comp (σ e)).toFun) z.1
    by_cases h : ∃ e, z.1 ∈ (b e).range
    · obtain ⟨e, q, hq⟩ := h
      rw [← hq, bandsMap_toFun hb, bandsMap_toFun hb, bandsMap_toFun hb]
      rfl
    · simp [bandsMap_of_notMem _ (not_exists.1 h)]
  rw [framedMap, framedMap, framedMap, ← hc, tangentMap_comp
    ((contMDiff_thickMap _).mdifferentiable (by simp))
    ((contMDiff_thickMap _).mdifferentiable (by simp))]
  rfl

end Canon.Skein
