import Canon.TangleGeneral.Higher.Proofs.SheetPatch
import Canon.TangleGeneral.Higher.Proofs.Members.Frame

/-!
# Graphs over fields of planes

A plane field is a family of idempotent maps of the horizontal coordinates of rank `n + 1`, smooth
in the parameter.  A smooth function of the horizontal coordinates and the parameter has a graph
over the planes through given centres, which in boxes is a family of bordisms as soon as it is
submersive over their intervals.  Nothing here uses coordinates on the planes, which have no
natural choice, so the graphs restrict along maps of vertices and depend on these data alone.

## Main definitions

* `TangleGeneral.Higher.IsPlaneField P`: the fields of planes.
* `TangleGeneral.Higher.planeGraphSet c P h J`: the graph in boxes.
* `TangleGeneral.Higher.IsPlanePlaced`: submersivity over the intervals, read on the planes.
* `TangleGeneral.Higher.planeGraphBordism`: the family of bordisms.

## Main results

* `TangleGeneral.Higher.exists_planePatch`: its patches.
* `TangleGeneral.Higher.planeGraphSet_spatial`: naturality.
-/

open Set Function Filter HigherBord HigherTangle
open scoped ContDiff Topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {kk : Fin (k + (n + 1)) → ℕ}

/-- **A field of planes of the horizontal coordinates**: idempotents of rank `n + 1`, smooth in
the parameter. -/
structure IsPlaneField (P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :
    Prop where
  /-- They are smooth in the parameter. -/
  contDiff : ContDiff ℝ ∞ P
  /-- They are idempotent on the simplex. -/
  idem : ∀ (s : ExtSimplex l) y, P s.1 (P s.1 y) = P s.1 y
  /-- They have rank `n + 1`. -/
  finrank_range : ∀ s : ExtSimplex l,
    Module.finrank ℝ (LinearMap.range (P s.1).toLinearMap) = n + 1

variable {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}

/-- **The graph over the planes** through the centres, in boxes. -/
def planeGraphSet (c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (J : ∀ i, IntSimplex (kk i) l) :
    Set (Total 0 (k + (n + 1)) l) :=
  {x | x.2 ∈ boxFamily J ∧
    P x.2.2.1 (horizontal k n x.2.1 - c x.2.2.1) = horizontal k n x.2.1 - c x.2.2.1 ∧
    x.2.1 (Fin.last (k + n)) = h (horizontal k n x.2.1, x.2.2.1)}

/-- **The graph restricts along maps of vertices.** -/
theorem planeGraphSet_spatial (f : Fin (m + 1) → Fin (l + 1)) (J : ∀ i, IntSimplex (kk i) l) :
    planeGraphSet (c ∘ ExtSimplex.pushforward f) (P ∘ ExtSimplex.pushforward f)
        (fun z ↦ h (z.1, ExtSimplex.pushforward f z.2)) (fun i ↦ (J i).spatial f) =
      Total.map f ⁻¹' planeGraphSet c P h J :=
  rfl

/-- A tangent vector of the graph over a vector of the plane. -/
def graphVector (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (y : Fin (k + n) → ℝ)
    (w : Fin (l + 1) → ℝ) : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) :=
  horizontalIncl k n +
    ((fderiv ℝ h (y, w)).comp (ContinuousLinearMap.inl ℝ _ _)).smulRight (lastUnit k n)

/-- Its horizontal coordinates. -/
@[simp]
theorem horizontal_graphVector (y : Fin (k + n) → ℝ) (w : Fin (l + 1) → ℝ)
    (v : Fin (k + n) → ℝ) : horizontal k n (graphVector h y w v) = v := by
  simp [graphVector]

/-- **The graph is placed**: over the intervals of each direction its tangent vectors are
submersive to the coordinates from this direction on. -/
def IsPlanePlaced (c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ)
    (P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
    (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (J : ∀ i, IntSimplex (kk i) l) : Prop :=
  ∀ x ∈ planeGraphSet c P h J, ∀ i j,
    (J i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (J i).b j x.2.2 →
      ∀ w : {r : Fin (k + (n + 1)) // i ≤ r} → ℝ, ∃ u, P x.2.2.1 u = u ∧
        ∀ r, graphVector h (horizontal k n x.2.1) x.2.2.1 u r.1 = w r

section Patch

variable (hP : IsPlaneField P)
include hP

/-- **Frames of the planes near a parameter**, smooth in the parameter, with the planes as
images. -/
theorem exists_planeFrame (s₀ : ExtSimplex l) :
    ∃ (E : (Fin (l + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))
      (O : Set (Fin (l + 1) → ℝ)), ContDiff ℝ ∞ E ∧ IsOpen O ∧ s₀.1 ∈ O ∧
        (∀ w ∈ O, Injective (E w)) ∧
        ∀ s : ExtSimplex l, s.1 ∈ O → ∀ y, P s.1 y = y ↔ ∃ v, E s.1 v = y := by
  have hmem : ∀ (s : ExtSimplex l) y, P s.1 y = y ↔ y ∈ LinearMap.range (P s.1).toLinearMap :=
    fun s y ↦ ⟨fun e ↦ ⟨y, e⟩, by rintro ⟨v, rfl⟩; exact hP.idem s v⟩
  let e : (Fin (n + 1) → ℝ) ≃ₗ[ℝ] LinearMap.range (P s₀.1).toLinearMap :=
    LinearEquiv.ofFinrankEq _ _ (by rw [hP.finrank_range, Module.finrank_fin_fun])
  let B : (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ) :=
    ((Submodule.subtype _).comp e.toLinearMap).toContinuousLinearMap
  let E := fun w ↦ (P w).comp B
  have hE : ContDiff ℝ ∞ E := hP.contDiff.clm_comp contDiff_const
  have hB : ∀ v, P s₀.1 (B v) = B v := fun v ↦ (hmem s₀ _).2 (e v).2
  have h₀ : Injective (E s₀.1) := fun v v' he ↦ by
    simp only [E, ContinuousLinearMap.comp_apply, hB] at he
    exact e.injective (Subtype.ext he)
  refine ⟨E, {w | Injective (E w)}, hE, ContinuousLinearMap.isOpen_injective.preimage hE.continuous,
    h₀, fun _ hw ↦ hw, fun s hs y ↦ ?_⟩
  have hle : LinearMap.range (E s.1).toLinearMap ≤ LinearMap.range (P s.1).toLinearMap := by
    rintro _ ⟨v, rfl⟩
    exact ⟨B v, rfl⟩
  rw [hmem, ← Submodule.eq_of_le_of_finrank_eq hle (by
    rw [hP.finrank_range, LinearMap.finrank_range_of_inj hs, Module.finrank_fin_fun])]
  exact Iff.rfl

/-- **Near each point the graph is a patch of sheets**, moved by the tangent vectors over the
planes. -/
theorem exists_planePatch (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h)
    (J : ∀ i, IntSimplex (kk i) l) {x : Total 0 (k + (n + 1)) l}
    (hx : x ∈ planeGraphSet c P h J) :
    ∃ (W : Set (Ambient 0 (k + (n + 1)) l)) (dom : Set ((Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ)))
      (φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
      (coord : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → Fin (n + 1) → ℝ),
      IsSheetPatch (planeGraphSet c P h J) W dom φ coord ∧ x.toAmbient ∈ W ∧
        ∀ τ (s : ExtSimplex l), (τ, s.1) ∈ dom →
          (∀ v, fderiv ℝ φ (τ, s.1) (v, 0) = graphVector h (horizontal k n (φ (τ, s.1))) s.1
            (horizontal k n (fderiv ℝ φ (τ, s.1) (v, 0)))) ∧
          ∀ u, P s.1 u = u ↔ ∃ v, horizontal k n (fderiv ℝ φ (τ, s.1) (v, 0)) = u := by
  obtain ⟨E, O, hE, hO, hxO, hinj, hrange⟩ := exists_planeFrame hP x.2.2
  obtain ⟨W₀, hW₀, hW₀J⟩ := exists_isOpen_ambient_box 0 J
  let φ : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ := fun q ↦
    horizontalIncl k n (c q.2 + E q.2 q.1) + h (c q.2 + E q.2 q.1, q.2) • lastUnit k n
  let coord : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l → Fin (n + 1) → ℝ := fun q ↦
    leftInverse (E q.2.1) (horizontal k n q.1 - c q.2.1)
  have hy : ContDiff ℝ ∞ fun q : (Fin (n + 1) → ℝ) × (Fin (l + 1) → ℝ) ↦ c q.2 + E q.2 q.1 :=
    (hc.comp contDiff_snd).add ((hE.comp contDiff_snd).clm_apply contDiff_fst)
  have hφ : ContDiff ℝ ∞ φ := ((horizontalIncl k n).contDiff.comp hy).add
    ((hh.comp (hy.prodMk contDiff_snd)).smul contDiff_const)
  have hhor : ∀ q, horizontal k n (φ q) = c q.2 + E q.2 q.1 := fun q ↦ by simp [φ]
  have hlast : ∀ q, φ q (Fin.last (k + n)) = h (c q.2 + E q.2 q.1, q.2) := fun q ↦ by
    simp [φ, lastUnit, horizontalIncl]
  have hd : ∀ q v, fderiv ℝ φ q (v, 0) = graphVector h (horizontal k n (φ q)) q.2 (E q.2 v) := by
    intro q v
    have h₁ : HasFDerivAt (fun τ ↦ c q.2 + E q.2 τ) (E q.2) q.1 := (E q.2).hasFDerivAt.const_add _
    have h₂ := ((hh.differentiable (by simp) (c q.2 + E q.2 q.1, q.2)).hasFDerivAt.comp q.1
      (h₁.prodMk (hasFDerivAt_const q.2 q.1))).smul_const (lastUnit k n)
    have h₄ : HasFDerivAt (fun τ ↦ φ (τ, q.2))
        ((fderiv ℝ φ q).comp (ContinuousLinearMap.inl ℝ _ _)) q.1 :=
      HasFDerivAt.comp (g := φ) q.1 ((hφ.differentiable (by simp) q).hasFDerivAt)
        (hasFDerivAt_prodMk_left q.1 q.2)
    have h₃ := (((horizontalIncl k n).hasFDerivAt.comp q.1 h₁).add h₂).unique h₄
    refine (DFunLike.congr_fun h₃ v).symm.trans ?_
    simp [hhor, graphVector]
  refine ⟨W₀ ∩ (fun e ↦ e.2.2) ⁻¹' O, {q | q.2 ∈ O}, φ, coord,
    ⟨hW₀.inter (hO.preimage continuous_snd.snd), hO.preimage continuous_snd, hφ.contDiffOn,
      fun τ s hs _ v v' e ↦ hinj s.1 hs ?_, fun z hz ↦ ?_, fun τ s hs _ ↦ ?_, ?_⟩,
    ⟨(hW₀J x).2 hx.1, hxO⟩, fun τ s hs ↦ ⟨fun v ↦ by simp [hd], fun u ↦ ?_⟩⟩
  · simpa [hd] using congrArg (horizontal k n) e
  · refine ⟨fun ⟨_, hz₁, hz₂⟩ ↦ ?_, fun ⟨τ, hs, e⟩ ↦ ⟨(hW₀J z).1 hz.1, ?_, ?_⟩⟩
    · obtain ⟨τ, hτ⟩ := (hrange z.2.2 hz.2 _).1 hz₁
      refine ⟨τ, hz.2, funext fun i ↦ ?_⟩
      have e : c z.2.2.1 + E z.2.2.1 τ = horizontal k n z.2.1 := by rw [hτ]; abel
      induction i using Fin.lastCases with
      | last => exact hz₂.trans ((congrArg (fun y ↦ h (y, z.2.2.1)) e.symm).trans
          (hlast (τ, z.2.2.1)).symm)
      | cast i =>
        refine (congrFun e i).symm.trans ?_
        exact (congrFun (hhor (τ, z.2.2.1)) i).symm
    · rw [e, hhor, add_sub_cancel_left]
      exact (hrange z.2.2 hs _).2 ⟨τ, rfl⟩
    · rw [e, hlast, hhor]
  · show leftInverse (E s.1) (horizontal k n (φ (τ, s.1)) - c s.1) = τ
    rw [hhor, add_sub_cancel_left]
    exact leftInverse_apply (hinj s.1 hs) τ
  · intro q hq
    refine ContinuousAt.continuousWithinAt ?_
    have hs : ContinuousAt (fun q : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ q.2.1) q :=
      (continuous_subtype_val.comp continuous_snd).continuousAt
    refine ContinuousAt.clm_apply (ContinuousAt.comp (g := leftInverse)
      (f := fun q : (Fin (k + (n + 1)) → ℝ) × ExtSimplex l ↦ E q.2.1)
      (continuousAt_leftInverse (hinj _ hq.1.2)) (hE.continuous.continuousAt.comp hs)) ?_
    exact ((horizontal k n).continuous.comp continuous_fst).continuousAt.sub
      (hc.continuous.continuousAt.comp hs)
  · rw [hrange s hs]
    exact exists_congr fun v ↦ by simp [hd]

/-- **The family of bordisms of a placed graph over planes.** -/
def planeGraphBordism (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h)
    (J : ∀ i, IntSimplex (kk i) l) (hJ : IsPlanePlaced c P h J) :
    PBordSimplex 0 (n + 1) (k + (n + 1)) kk l :=
  patchBordism (S := planeGraphSet c P h J) J (fun _ hx ↦ hx.1)
    (fun Q hQ hQc ↦ by
      have hp : Continuous fun x : Total 0 (k + (n + 1)) l ↦ horizontal k n x.2.1 :=
        (horizontal k n).continuous.comp continuous_snd.fst
      have hs : Continuous fun x : Total 0 (k + (n + 1)) l ↦ x.2.2.1 :=
        continuous_subtype_val.comp continuous_snd.snd
      have hd := hp.sub (hc.continuous.comp hs)
      have hcl : IsClosed {x : Total 0 (k + (n + 1)) l |
          P x.2.2.1 (horizontal k n x.2.1 - c x.2.2.1) = horizontal k n x.2.1 - c x.2.2.1 ∧
          x.2.1 (Fin.last (k + n)) = h (horizontal k n x.2.1, x.2.2.1)} :=
        (isClosed_eq ((hP.contDiff.continuous.comp hs).clm_apply hd) hd).inter
          (isClosed_eq ((continuous_apply _).comp continuous_snd.fst)
            (hh.continuous.comp (hp.prodMk hs)))
      have he : planeGraphSet c P h J ∩ Prod.snd ⁻¹' Q = (univ ×ˢ Q) ∩ {x |
          P x.2.2.1 (horizontal k n x.2.1 - c x.2.2.1) = horizontal k n x.2.1 - c x.2.2.1 ∧
          x.2.1 (Fin.last (k + n)) = h (horizontal k n x.2.1, x.2.2.1)} :=
        Set.ext fun x ↦ ⟨fun hx ↦ ⟨⟨trivial, hx.2⟩, hx.1.2⟩,
          fun hx ↦ ⟨⟨hQ hx.1.2, hx.2⟩, hx.1.2⟩⟩
      rw [he]
      exact ((isCompact_univ (X := Fin 0 → ℝ)).prod hQc).inter_right hcl)
    (fun x hx ↦ by
      obtain ⟨W, dom, φ, coord, hp, hxW, -⟩ := exists_planePatch hP hc hh J hx
      exact ⟨W, dom, φ, coord, hp, hxW⟩)
    fun i j x hx h₁ h₂ ↦ by
      obtain ⟨W, dom, φ, coord, hp, hxW, hv⟩ := exists_planePatch hP hc hh J hx
      obtain ⟨hτ, hxe⟩ := hp.coord_spec hx hxW
      refine ⟨W, dom, φ, coord, hp, hxW, fun w ↦ ?_⟩
      obtain ⟨u, hu, huw⟩ := hJ x hx i j h₁ h₂ w
      obtain ⟨v, hev⟩ := ((hv _ x.2.2 hτ).2 u).1 hu
      refine ⟨v, funext fun r ↦ ?_⟩
      beta_reduce
      rw [(hv _ x.2.2 hτ).1 v, hev, ← hxe]
      exact huw r

end Patch

end TangleGeneral.Higher
