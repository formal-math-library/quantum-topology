/-
The stabilisations of the torus diagram are not those of its mirror image.
-/
import Canon.Lemmas.HandleCalculus.DiagramMoveLaws
import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Topology.PermuteComponents
import Canon.Lemmas.Trisection.TorusMirror

/-!
# Stabilisations of the torus diagram

In a stabilisation of the torus diagram the three curves of the torus are the only ones of three
colours that meet pairwise, for the two parallel curves of a block of the stabilising summand do
not meet.  So a common stabilisation of the torus diagram and of its mirror image would give a
map between neighbourhoods of the three geodesics that keeps each of them and reverses
orientation.  There is none, by the signs of the three crossings.

## Main results

* `Trisection.TorusDiagram.not_mapsTo_curves`: there is no such map.
* `Trisection.TorusDiagram.not_isStabilisation_mirror`: no diagram is a stabilisation of both.
-/

open Set Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace Trisection.TorusDiagram

open Manifold

section LocalMap

variable {φ : FlatTorus 2 → FlatTorus 2}

/-- The differential of a map of the torus, read in the plane. -/
def slope (φ : FlatTorus 2 → FlatTorus 2) (q : FlatTorus 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv (𝓡 2) (𝓡 2) φ q

/-- Where a map of the torus reverses orientation, its differential is injective and has negative
determinant. -/
theorem injective_slope_and_cross_neg {q : FlatTorus 2}
    (h : (FlatTorus.orientation 2).PreservesAt (-FlatTorus.orientation 2) φ q) :
    Function.Injective (slope φ q) ∧ cross (slope φ q !₂[1, 0]) (slope φ q !₂[0, 1]) < 0 := by
  obtain ⟨A, hA, hmap⟩ := h
  replace hmap := (Manifold.Orientation.reindex_finCongr_self _ _).symm.trans hmap
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := A
  have hL : ∀ v, L v = slope φ q v := hA
  refine ⟨fun v w h => L.injective (by rw [hL, hL, h]), ?_⟩
  have hdet : LinearMap.det (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) < 0 :=
    (_root_.Orientation.map_eq_neg_iff_det_neg ((_root_.Manifold.Orientation.euclidean 2).toFun 0)
      L (Fintype.card_fin _)).1 hmap
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis,
    Matrix.det_fin_two] at hdet
  have e0 : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) = !₂[1, 0] := by
    ext i; fin_cases i <;> simp
  have e1 : EuclideanSpace.single (1 : Fin 2) (1 : ℝ) = !₂[0, 1] := by
    ext i; fin_cases i <;> simp
  simpa [LinearMap.toMatrix_apply, hL, e0, e1, cross, mul_comm] using hdet

/-- A map that reverses orientation and keeps a geodesic moves along it in a constant direction. -/
theorem exists_slope_sign (hφ : ∀ c u, ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ (curves c 0 u) ∧
      (FlatTorus.orientation 2).PreservesAt (-FlatTorus.orientation 2) φ (curves c 0 u))
    (hφc : ∀ c u, φ (curves c 0 u) ∈ range (curves c 0)) (c : Fin 3) :
    ∃ a : ℝ → ℝ, (∀ t, slope φ (curves c 0 (Circle.exp t))
        !₂[(TorusCurves.dir c).1, (TorusCurves.dir c).2] =
          a t • !₂[(TorusCurves.dir c).1, (TorusCurves.dir c).2]) ∧ ∀ s t, 0 < a s * a t := by
  set v : EuclideanSpace ℝ (Fin 2) := !₂[(TorusCurves.dir c).1, (TorusCurves.dir c).2] with hv
  set f : ℝ → FlatTorus 2 := fun s => φ (curves c 0 (Circle.exp s)) with hfdef
  have hp : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun s : ℝ => curves c 0 (Circle.exp s) := by
    simp only [TorusCurves.curves_exp]
    exact TorusCurves.contMDiff_proj_path _ _ c
  have hf : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ f := fun s => (hφ c (Circle.exp s)).1.comp s (hp s)
  have hvel : ∀ t, (2 * π) • mfderiv 𝓘(ℝ) (𝓡 2) f t (1 : ℝ) =
      slope φ (curves c 0 (Circle.exp t)) v := fun t => by
    have h := mfderiv_comp_apply t (g := φ) ((hφ c (Circle.exp t)).1.mdifferentiableAt (by simp))
      (hp.mdifferentiable (by simp) t) (1 : ℝ)
    rw [TorusCurves.mfderiv_curves, TorusCurves.vel_id] at h
    rw [hfdef, show (fun s => φ (curves c 0 (Circle.exp s))) =
      φ ∘ fun s : ℝ => curves c 0 (Circle.exp s) from rfl, h]
    refine (congrArg ((2 * π) • ·) (map_smul (slope φ _) _ _)).trans ?_
    exact smul_inv_smul₀ (by positivity) _
  have hcont : Continuous fun t => slope φ (curves c 0 (Circle.exp t)) v := by
    have h1 : Continuous fun t : ℝ =>
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm (t, (1 : ℝ))) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp (by fun_prop)
    have h2 := FlatTorus.continuous_tangentBundle_snd.comp
      ((hf.continuous_tangentMap (by simp)).comp h1)
    exact (h2.const_smul (2 * π)).congr hvel
  have hline : ∀ t, normal c (slope φ (curves c 0 (Circle.exp t)) v) = 0 := fun t => by
    have h := normal_mfderiv_eq_zero c (hf.mdifferentiable (by simp) t) fun s => hφc c _
    rw [← hvel]
    exact (map_smul (normal c) _ _).trans ((congrArg ((2 * π) • ·) h).trans (smul_zero _))
  let k : Fin 2 := ![0, 1, 0] c
  have heq : ∀ t, slope φ (curves c 0 (Circle.exp t)) v =
      slope φ (curves c 0 (Circle.exp t)) v k • v := fun t => by
    have h := hline t
    ext i
    fin_cases c <;> fin_cases i <;> simp [normal, k, v, TorusCurves.dir] at h ⊢ <;> linarith
  refine ⟨fun t => slope φ (curves c 0 (Circle.exp t)) v k, heq, fun s t => ?_⟩
  have hk : Continuous fun r => slope φ (curves c 0 (Circle.exp r)) v k :=
    (EuclideanSpace.proj k).continuous.comp hcont
  have hne : ∀ r, slope φ (curves c 0 (Circle.exp r)) v k ≠ 0 := fun r h0 => by
    have hz := heq r
    rw [h0, zero_smul, ← map_zero (slope φ (curves c 0 (Circle.exp r)))] at hz
    have h' := congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w k)
      ((injective_slope_and_cross_neg (hφ c _).2).1 hz)
    fin_cases c <;> simp [k, v, TorusCurves.dir] at h'
  by_contra hle
  rcases mul_neg_iff.1 (lt_of_le_of_ne (not_lt.1 hle) (mul_ne_zero (hne s) (hne t))) with h | h
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ t) (mem_univ s)
      hk.continuousOn ⟨h.2.le, h.1.le⟩
    exact hne r hr
  · obtain ⟨r, -, hr⟩ := isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t)
      hk.continuousOn ⟨h.1.le, h.2.le⟩
    exact hne r hr

/-- **No map of neighbourhoods of the three geodesics that reverses orientation keeps each of
them**: the products of two of the three directions would all be negative. -/
theorem not_mapsTo_curves (hφ : ∀ c u, ContMDiffAt (𝓡 2) (𝓡 2) ∞ φ (curves c 0 u) ∧
      (FlatTorus.orientation 2).PreservesAt (-FlatTorus.orientation 2) φ (curves c 0 u)) :
    ¬ ∀ c u, φ (curves c 0 u) ∈ range (curves c 0) := fun hφc => by
  choose a ha hpos using exists_slope_sign hφ hφc
  have e := fun s t => TorusCurves.curves_eq_iff TorusCurves.Shear.id π (0 : Fin 1) 0 s t
  have q01 : curves 0 0 (Circle.exp 0) = curves 1 0 (Circle.exp 0) :=
    (e _ _).1.2 ⟨Circle.exp_zero, Circle.exp_zero⟩
  have q12 : curves 1 0 (Circle.exp π) = curves 2 0 (Circle.exp 0) :=
    (e _ _).2.1.2 ⟨rfl, Circle.exp_zero⟩
  have q20 : curves 2 0 (Circle.exp π) = curves 0 0 (Circle.exp π) :=
    (e _ _).2.2.2 ⟨TorusCurves.exp_pi_inv.symm, TorusCurves.exp_pi_inv.symm⟩
  have key : ∀ {c c' : Fin 3} {s t : ℝ}, c ≠ c' →
      curves c 0 (Circle.exp s) = curves c' 0 (Circle.exp t) → a c s * a c' t < 0 := by
    intro c c' s t hc h
    have hL := ha c s
    have hL' := ha c' t
    have hneg := (injective_slope_and_cross_neg (hφ c (Circle.exp s)).2).2
    rw [← h] at hL'
    generalize slope φ (curves c 0 (Circle.exp s)) = L at hL hL' hneg
    have hlin : ∀ x y : ℝ, L !₂[x, y] = x • L !₂[1, 0] + y • L !₂[0, 1] := fun x y => by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext i; fin_cases i <;> simp
    rw [hlin] at hL hL'
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hL
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hL
    have h0' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hL'
    have h1' := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hL'
    simp at h0 h1 h0' h1'
    have hd : (TorusCurves.dir c).1 * (TorusCurves.dir c').2 -
        (TorusCurves.dir c).2 * (TorusCurves.dir c').1 ≠ 0 := by
      fin_cases c <;> fin_cases c' <;> first | exact absurd rfl hc | simp [TorusCurves.dir]
    refine (mul_right_cancel₀ hd ?_).trans_lt hneg
    unfold cross
    linear_combination -((TorusCurves.dir c).1 * (L !₂[1, 0]).ofLp 0 +
      (TorusCurves.dir c).2 * (L !₂[0, 1]).ofLp 0) * h1' -
      a c' t * (TorusCurves.dir c').2 * h0 + ((TorusCurves.dir c).1 * (L !₂[1, 0]).ofLp 1 +
      (TorusCurves.dir c).2 * (L !₂[0, 1]).ofLp 1) * h0' + a c' t * (TorusCurves.dir c').1 * h1
  have p := mul_pos (mul_pos (hpos 0 0 π) (hpos 1 0 π)) (hpos 2 π 0)
  have n := mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (key (by decide) q01)
    (key (by decide) q20)) (key (by decide) q12)
  linarith [show a 0 0 * a 0 π * (a 1 0 * a 1 π) * (a 2 π * a 2 0) =
    a 0 0 * a 1 0 * (a 2 π * a 0 π) * (a 1 π * a 2 0) by ring]

end LocalMap

/-- In a stabilisation of a diagram `T` three connected sets of points on curves of the three
colours that meet pairwise lie on the curves of `T`. -/
theorem exists_map_of_isStabilisation {T T' : Diagram} (h : IsStabilisation T T') :
    ∃ (E : Set T.surface.carrier) (f : T.surface.carrier → T'.surface.carrier),
      IsClosed E ∧ (∀ c, Disjoint E (T.system c)) ∧ IsLocalDiffeomorphOn (𝓡 2) (𝓡 2) ∞ f Eᶜ ∧
      (∀ x ∉ E, T.surface.orientation.PreservesAt T'.surface.orientation f x) ∧ InjOn f Eᶜ ∧
      (∀ c, f '' T.system c ⊆ T'.system c) ∧
      ∀ Γ : Fin 3 → Set T'.surface.carrier, (∀ c, IsPreconnected (Γ c) ∧ Γ c ⊆ T'.system c) →
        (∀ c d, (Γ c ∩ Γ d).Nonempty) → ∀ c, Γ c ⊆ f '' T.system c := by
  obtain ⟨T₀, e, e₀, f, f₀, h₀, he, -, he₀, -, hd, hd₀, hf, hf₀, ho, -, hi, hi₀, -, -, hov,
    hsys⟩ := h
  have hb : closedBall (0 : ℂ) (1 / 2) ⊆ closedBall 0 2 :=
    closedBall_subset_closedBall (by norm_num)
  have hS : ∀ c, T.system c ⊆ (e '' closedBall 0 (1 / 2))ᶜ := fun c x hx hxe =>
    disjoint_left.1 (hd c) (image_mono hb hxe) hx
  have hS₀ : ∀ c, T₀.system c ⊆ (e₀ '' closedBall 0 (1 / 2))ᶜ := fun c x hx hxe =>
    disjoint_left.1 (hd₀ c) (image_mono hb hxe) hx
  have hmix : ∀ {c c' x y}, x ∈ T.system c → y ∈ T₀.system c' → f x ≠ f₀ y := by
    intro c c' x y hx hy hxy
    obtain ⟨z, -, hz2, rfl, -⟩ := hov x (hS c hx) y (hS₀ c' hy) hxy
    exact disjoint_left.1 (hd c) (mem_image_of_mem e (mem_closedBall_zero_iff.2 hz2.le)) hx
  refine ⟨e '' closedBall 0 (1 / 2), f,
    ((isCompact_closedBall _ _).image he.continuous).isClosed,
    fun c => disjoint_left.2 fun x hx hx' => hS c hx' hx, hf, ho, hi,
    fun c => (subset_union_left).trans (hsys c).ge, fun Γ hΓ hΓΓ => ?_⟩
  obtain ⟨ε, hε, hpar⟩ := HandleCalculus.DiagramMoves.blocks_meet h₀
  have hcomp : ∀ {T : Diagram} (c : Fin 3) (i : Fin T.genus), IsCompact (range (T.curve c i)) :=
    fun {T} c i => isCompact_range (T.isSmoothEmbedding c i).isEmbedding.continuous
  have hcurve : ∀ c i, range (T₀.curve c i) ⊆ T₀.system c := fun c i =>
    subset_iUnion (fun i => range (T₀.curve c i)) i
  let K : Option (Fin 3) → Set T'.surface.carrier := fun o => o.elim (f '' ⋃ c, T.system c) fun b =>
    f₀ '' ⋃ c, range (T₀.curve c (ε c b))
  have hKc : ∀ o, IsClosed (K o) := by
    rintro (- | b)
    · exact ((isCompact_iUnion fun c => isCompact_iUnion fun i => hcomp c i).image_of_continuousOn
        fun x hx => (hf ⟨x, iUnion_subset hS hx⟩).contMDiffAt.continuousAt
          |>.continuousWithinAt).isClosed
    · exact ((isCompact_iUnion fun c => hcomp c _).image_of_continuousOn fun x hx => (hf₀ ⟨x,
        iUnion_subset (fun c => (hcurve c _).trans (hS₀ c)) hx⟩).contMDiffAt.continuousAt
          |>.continuousWithinAt).isClosed
  have hKd : Pairwise (Function.onFun Disjoint K) := by
    have h1 : ∀ b, Disjoint (K none) (K (some b)) := fun b => by
      refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain ⟨c, hx⟩ := mem_iUnion.1 hx
      obtain ⟨c', hy⟩ := mem_iUnion.1 hy
      exact hmix hx (hcurve _ _ hy) hxy.symm
    rintro (- | b) (- | b') hne
    · exact absurd rfl hne
    · exact h1 b'
    · exact (h1 b).symm
    · refine disjoint_left.2 ?_
      rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      obtain ⟨c, hx⟩ := mem_iUnion.1 hx
      obtain ⟨c', hy⟩ := mem_iUnion.1 hy
      obtain rfl := hi₀ (hS₀ _ (hcurve _ _ hy)) (hS₀ _ (hcurve _ _ hx)) hxy
      exact disjoint_left.1 (hε b b' c c' fun e => hne (congrArg some e)) hx hy
  have hcov : ⋃ c, Γ c ⊆ ⋃ o, K o := by
    refine iUnion_subset fun c => (hΓ c).2.trans ((hsys c).le.trans ?_)
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · exact mem_iUnion.2 ⟨none, x, mem_iUnion.2 ⟨c, hx⟩, rfl⟩
    · obtain ⟨i, hx⟩ := mem_iUnion.1 hx
      exact mem_iUnion.2 ⟨some ((ε c).symm i), x, mem_iUnion.2 ⟨c, by simpa using hx⟩, rfl⟩
  have hΓp : IsPreconnected (⋃ c, Γ c) :=
    IsPreconnected.iUnion_of_reflTransGen (fun c => (hΓ c).1) fun c d => .single (hΓΓ c d)
  obtain ⟨y, hy, -⟩ := hΓΓ 0 0
  obtain ⟨o, ho⟩ := mem_iUnion.1 (hcov (mem_iUnion.2 ⟨0, hy⟩))
  have hsub := hΓp.subset_of_subset_iUnion_of_isClosed hKc hKd hcov ⟨y, mem_iUnion.2 ⟨0, hy⟩, ho⟩
  rcases o with - | b
  · intro c y hy
    rcases (hsys c).le ((hΓ c).2 hy) with h | ⟨x, hx, rfl⟩
    · exact h
    · obtain ⟨x', hx', e⟩ := hsub (mem_iUnion.2 ⟨c, hy⟩)
      obtain ⟨c', hx'⟩ := mem_iUnion.1 hx'
      exact absurd e (hmix hx' hx)
  · exfalso
    have key : ∀ c, ∀ y ∈ Γ c, ∃ x ∈ range (T₀.curve c (ε c b)), f₀ x = y := by
      intro c y hy
      obtain ⟨x, hx, rfl⟩ := hsub (mem_iUnion.2 ⟨c, hy⟩)
      obtain ⟨c', hx⟩ := mem_iUnion.1 hx
      rcases (hsys c).le ((hΓ c).2 hy) with ⟨x', hx', e⟩ | ⟨x', hx', e⟩
      · exact absurd e (hmix hx' (hcurve _ _ hx))
      · obtain rfl := hi₀ (hS₀ _ hx') (hS₀ _ (hcurve _ _ hx)) e
        obtain ⟨i, hi⟩ := mem_iUnion.1 hx'
        obtain ⟨b', rfl⟩ := (ε c).surjective i
        obtain rfl : b = b' := by
          by_contra hne
          exact disjoint_left.1 (hε b b' c' c hne) hx hi
        exact ⟨x', hi, rfl⟩
    obtain ⟨y, h1, h2⟩ := hΓΓ (b + 1) (b + 2)
    obtain ⟨x, hx, rfl⟩ := key _ _ h1
    obtain ⟨x', hx', e'⟩ := key _ _ h2
    obtain rfl := hi₀ (hS₀ _ (hcurve _ _ hx')) (hS₀ _ (hcurve _ _ hx)) e'
    exact disjoint_left.1 (hpar b).1 hx hx'

/-- **No diagram is a stabilisation both of the torus diagram and of its mirror image.** -/
theorem not_isStabilisation_mirror {T' : Diagram} (h : IsStabilisation diagram T') :
    ¬ IsStabilisation mirror T' := fun h' => by
  obtain ⟨E, f, hE, hd, hf, ho, hi, -, hkey⟩ := exists_map_of_isStabilisation h
  obtain ⟨E', f', hE', hd', hf', ho', -, hsub, -⟩ := exists_map_of_isStabilisation h'
  have hU : ∀ c, diagram.system c = range (curves c 0) := fun c => by
    ext x
    exact mem_iUnion.trans ⟨fun ⟨i, h⟩ => Subsingleton.elim (α := Fin 1) i 0 ▸ h,
      fun h => ⟨(0 : Fin 1), h⟩⟩
  have hU' : ∀ c, mirror.system c = range (curves c 0) := hU
  replace hd : ∀ c u, curves c 0 u ∉ E := fun c u hu =>
    disjoint_left.1 (hd c) hu ((hU c).ge (mem_range_self u))
  replace hd' : ∀ c u, curves c 0 u ∉ E' := fun c u hu =>
    disjoint_left.1 (hd' c) hu ((hU' c).ge (mem_range_self u))
  have hc : ∀ c, Continuous (curves c 0) := fun c =>
    (diagram.isSmoothEmbedding c (0 : Fin 1)).isEmbedding.continuous
  have hmeet : ∀ c d, (range (curves c 0) ∩ range (curves d 0)).Nonempty := by
    have e := fun s t => TorusCurves.curves_eq_iff TorusCurves.Shear.id π (0 : Fin 1) 0 s t
    have h01 : (range (curves 0 0) ∩ range (curves 1 0)).Nonempty :=
      ⟨_, mem_range_self _, _, ((e _ _).1.2 ⟨rfl, rfl⟩).symm⟩
    have h12 : (range (curves 1 0) ∩ range (curves 2 0)).Nonempty :=
      ⟨_, mem_range_self _, _, ((e _ _).2.1.2 ⟨rfl, rfl⟩).symm⟩
    have h20 : (range (curves 2 0) ∩ range (curves 0 0)).Nonempty :=
      ⟨_, mem_range_self _, _, ((e _ _).2.2.2 ⟨rfl, rfl⟩).symm⟩
    intro c d
    fin_cases c <;> fin_cases d
    exacts [⟨_, mem_range_self 1, mem_range_self 1⟩, h01, inter_comm _ _ ▸ h20,
      inter_comm _ _ ▸ h01, ⟨_, mem_range_self 1, mem_range_self 1⟩, h12, h20,
      inter_comm _ _ ▸ h12, ⟨_, mem_range_self 1, mem_range_self 1⟩]
  have hlift : ∀ c u, ∃ y ∈ range (curves c 0), f y = f' (curves c 0 u) := fun c u =>
    (hU c).subst (motive := fun S => f' (curves c 0 u) ∈ f '' S) <|
      hkey (fun c => f' '' range (curves c 0))
        (fun c => ⟨(isPreconnected_range (hc c)).image f' <| by
          rintro _ ⟨u, rfl⟩
          exact (hf' ⟨_, hd' c u⟩).contMDiffAt.continuousAt.continuousWithinAt,
        (hU' c).subst (motive := fun S => f' '' S ⊆ T'.system c) (hsub c)⟩)
      (fun c d => by
        obtain ⟨x, h1, h2⟩ := hmeet c d
        exact ⟨f' x, mem_image_of_mem f' h1, mem_image_of_mem f' h2⟩) c
      (mem_image_of_mem f' (mem_range_self u))
  classical
  let φ : FlatTorus 2 → FlatTorus 2 := fun x =>
    if h : ∃ y : diagram.surface.carrier, y ∉ E ∧ f y = f' x then h.choose else x
  have hφ : ∀ {x y : diagram.surface.carrier}, y ∉ E → f y = f' x → φ x = y := fun {x y} hy e => by
    have h : ∃ y : diagram.surface.carrier, y ∉ E ∧ f y = f' x := ⟨y, hy, e⟩
    exact (dif_pos h).trans (hi h.choose_spec.1 hy (h.choose_spec.2.trans e.symm))
  refine not_mapsTo_curves (φ := φ) (fun c u => ?_) fun c u => ?_
  · obtain ⟨_, ⟨w, rfl⟩, e⟩ := hlift c u
    have hl := hf ⟨_, hd c w⟩
    have hl' := hf' ⟨_, hd' c u⟩
    have hg := hl.localInverse_contMDiffAt
    have hgf : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (hl.localInverse ∘ f') (curves c 0 u) :=
      ContMDiffAt.comp _ (e ▸ hg) hl'.contMDiffAt
    have hev : φ =ᶠ[𝓝 (curves c 0 u)] hl.localInverse ∘ f' := by
      have h1 := hl'.contMDiffAt.continuousAt.preimage_mem_nhds
        (e ▸ hl.localInverse_open_source.mem_nhds hl.localInverse_mem_source)
      have h0 : hl.localInverse (f' (curves c 0 u)) = curves c 0 w :=
        (congrArg hl.localInverse e.symm).trans
          (hl.localInverse_left_inv hl.localInverse_mem_target)
      have h2 := hgf.continuousAt.preimage_mem_nhds (hE.isOpen_compl.mem_nhds
        (h0.symm.subst (motive := fun z => z ∉ E) (hd c w)))
      filter_upwards [h1, h2] with z h1 h2
      exact hφ h2 (hl.localInverse_right_inv h1)
    have hgo : T'.surface.orientation.PreservesAt diagram.surface.orientation hl.localInverse
        (f (curves c 0 w)) :=
      (ho _ (hd c w)).of_comp_right ((Orientation.preservesAt_id _ _).congr_of_eventuallyEq
        hl.localInverse_eventuallyEq_left.symm) (hg.mdifferentiableAt (by simp))
        (hl.contMDiffAt.mdifferentiableAt (by simp))
    refine ⟨hgf.congr_of_eventuallyEq hev, (Orientation.PreservesAt.of_neg_left
      (Orientation.PreservesAt.comp (e ▸ hgo) (ho' _ (hd' c u))
        ((e ▸ hg).mdifferentiableAt (by simp))
        (hl'.contMDiffAt.mdifferentiableAt (by simp)))).congr_of_eventuallyEq hev.symm⟩
  · obtain ⟨_, ⟨w, rfl⟩, e⟩ := hlift c u
    exact hφ (hd c w) e ▸ mem_range_self w

end Trisection.TorusDiagram

end
