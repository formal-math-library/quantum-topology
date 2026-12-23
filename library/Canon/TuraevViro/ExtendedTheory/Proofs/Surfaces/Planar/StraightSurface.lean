/-
Extended surfaces from straight triangulations of planar surfaces.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.DerivativeSign
import Canon.Lemmas.Triangulation.StdSimplexMap
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.BoundaryClosure
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.PlanarSurface
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightClass
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightCoherence
import Canon.TuraevViro.ExtendedTheory.Proofs.Surfaces.Planar.StraightSign

/-!
# Extended surfaces from straight triangulations

A triangulation of a connected planar surface that a homeomorphism of the plane makes straight,
with expanding inverse of class `C¹` on the straight simplices, is an extended surface: regular
inside triangles, with the orderings of one sign of area positive and the circles as boundaries
of the discs.

## Main results

* `TuraevViro.Surfaces.exists_surface_of_straight`: the extended surface.
-/

open Function Set Filter Relation AbstractSimplicialComplex BordismB Manifold TriangulationB
open scoped Topology Manifold ContDiff ComplexConjugate

noncomputable section

namespace TuraevViro.Surfaces

/-- The linear map that sends `1` and `I` to two vectors. -/
def planeFrame (u w : ℂ) : ℂ →L[ℝ] ℂ :=
  Complex.reCLM.smulRight u + Complex.imCLM.smulRight w

theorem det_planeFrame (u w : ℂ) :
    LinearMap.det (planeFrame u w).toLinearMap = (conj u * w).im := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, planeFrame, Complex.coe_basisOneI_repr, Complex.coe_basisOneI,
    Complex.mul_im]
  ring

theorem injective_vecCons_three {α : Type*} [DecidableEq α] {a b c : α} (h1 : a ≠ b)
    (h2 : a ≠ c) (h3 : b ≠ c) :
    Injective ![a, b, c] ∧ Finset.univ.image ![a, b, c] = {a, b, c} := by
  refine ⟨fun i l e => ?_, by ext x; simp [Fin.exists_fin_succ, eq_comm]⟩
  fin_cases i <;> fin_cases l <;> simp_all [eq_comm]

section Straight

/-- The open triangle on the face `t` of a straight surface. -/
def openTriangle {X : Type*} [TopologicalSpace X] (T : TriangulationB X)
    (p : Fin T.numVertices → ℂ) (t : Finset (Fin T.numVertices)) : Set ℂ :=
  (fun y : T.complex.stdRealization => ∑ v, (y : Fin T.numVertices → ℝ) v • p v) ''
    {y | (y : Fin T.numVertices → ℝ) ∈ closedFace t ∧
      ∀ v ∈ t, 0 < (y : Fin T.numVertices → ℝ) v}

variable {X : Type*} [TopologicalSpace X] {T : TriangulationB X} {p : Fin T.numVertices → ℂ}

theorem isPreconnected_openSimplex :
    _root_.IsPreconnected (openSimplex 2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ⟨fun i => ?_, ?_⟩
  · have := (show (∀ i, 0 < x i) ∧ _ from hx).1 i
    have := (show (∀ i, 0 < y i) ∧ _ from hy).1 i
    simp
    rcases eq_or_lt_of_le ha with rfl | ha'
    · rw [zero_add] at hab; subst hab; simpa
    · positivity
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum]
    exact (convex_Iio (1 : ℝ)) (show (∀ i, 0 < x i) ∧ _ from hx).2
      (show (∀ i, 0 < y i) ∧ _ from hy).2 ha hb hab

/-- An open triangle is the image of the open simplex. -/
theorem openTriangle_eq_range {v : Fin 3 → Fin T.numVertices} (hv : Injective v)
    (hs : Finset.univ.image v ∈ T.faces) :
    openTriangle T p (Finset.univ.image v) = range fun t : openSimplex 2 =>
      ∑ w, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) w • p w := by
  classical
  have hy : ∀ t : openSimplex 2, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) ∈
      closedFace (Finset.univ.image v) :=
    fun t => map_mem_closedFace v (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _
  have hyv : ∀ t k, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) (v k) =
      barycentric t k := fun t k => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k
      (fun l hl hne => absurd (hv (Finset.mem_filter.1 hl).2) hne) (by simp)]
  ext z
  constructor
  · rintro ⟨y, ⟨hys, hpos⟩, rfl⟩
    have hsum : (y : Fin T.numVertices → ℝ) (v 0) + (y : Fin T.numVertices → ℝ) (v 1) +
        (y : Fin T.numVertices → ℝ) (v 2) = 1 := by
      have := hys.1.2
      rwa [← Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hys.2 w hw,
        Finset.sum_image fun a _ b _ h => hv h, Fin.sum_univ_three] at this
    have hp : ∀ k, 0 < (y : Fin T.numVertices → ℝ) (v k) := fun k =>
      hpos _ (Finset.mem_image_of_mem v (Finset.mem_univ k))
    let t : openSimplex 2 := ⟨!₂[(y : Fin T.numVertices → ℝ) (v 1),
      (y : Fin T.numVertices → ℝ) (v 2)], fun i => by
        fin_cases i <;> [exact hp 1; exact hp 2], by
        simp [Fin.sum_univ_two]; linarith [hp 0]⟩
    refine ⟨t, Finset.sum_congr rfl fun w _ => congrArg (· • p w) ?_⟩
    by_cases hw : w ∈ Finset.univ.image v
    · obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
      rw [hyv]
      fin_cases k
      · show 1 - ∑ i, t.1 i = _
        simp [t, Fin.sum_univ_two]; linarith
      · rfl
      · rfl
    · rw [hys.2 w hw]
      exact (hy t).2 w hw
  · rintro ⟨t, rfl⟩
    refine ⟨⟨_, closedFace_subset_realization T.complex hs (hy t)⟩, ⟨hy _, fun w hw => ?_⟩, rfl⟩
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hw
    show 0 < (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) (v k)
    rw [hyv]
    refine Fin.cases ?_ (fun i => ?_) k
    · exact sub_pos.2 t.2.2
    · exact t.2.1 i

/-- The open simplex is carried to an open triangle affinely. -/
theorem sum_barycentric_eq {v : Fin 3 → Fin T.numVertices} (hv : Injective v)
    (p : Fin T.numVertices → ℂ) (t : openSimplex 2) :
    ∑ w, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) w • p w =
      p (v 0) + planeFrame (p (v 1) - p (v 0)) (p (v 2) - p (v 0)) (planeToComplex t.1) := by
  classical
  have hout : ∀ w, w ∉ Finset.univ.image v →
      (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) w • p w = 0 := fun w hw => by
    rw [(map_mem_closedFace v (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _).2 w hw,
      zero_smul]
  have hyv : ∀ k, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) (v k) =
      barycentric t k := fun k => by
    rw [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Finset.sum_eq_single k
      (fun l hl hne => absurd (hv (Finset.mem_filter.1 hl).2) hne) (by simp)]
  have h0 : (barycentric t : Fin 3 → ℝ) 0 = 1 - t.1 0 - t.1 1 := by
    show 1 - ∑ i, t.1 i = _
    rw [Fin.sum_univ_two]; ring
  rw [← Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hout w hw,
    Finset.sum_image fun a _ b _ h => hv h, Fin.sum_univ_three, hyv, hyv, hyv, h0,
    show (barycentric t : Fin 3 → ℝ) 1 = t.1 0 from rfl,
    show (barycentric t : Fin 3 → ℝ) 2 = t.1 1 from rfl]
  simp [planeFrame, planeToComplex]
  ring

/-- An open triangle is open and connected, and derivatives are read through it with the area as
Jacobian. -/
theorem IsStraight.exists_frame (hst : IsStraight T p) {v : Fin 3 → Fin T.numVertices}
    (hv : Injective v) (hs : Finset.univ.image v ∈ T.faces) :
    IsOpen (openTriangle T p (Finset.univ.image v)) ∧
      _root_.IsPreconnected (openTriangle T p (Finset.univ.image v)) ∧
      ∃ Φ : openSimplex 2 → ℂ, range Φ = openTriangle T p (Finset.univ.image v) ∧
        (∀ t, Φ t = ∑ w, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) w • p w) ∧
        ∀ (k : ℂ → ℂ) (G : EuclideanSpace ℝ (Fin 2) → ℂ), (∀ t, k (Φ t) = G t.1) →
          ∀ (t : openSimplex 2) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ), HasFDerivAt G L t →
            ∃ M : ℂ →L[ℝ] ℂ, HasFDerivAt k M (Φ t) ∧
              LinearMap.det ((planeToComplex.symm.toLinearEquiv :
                  ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ L.toLinearMap) =
                LinearMap.det M.toLinearMap * area p (v 0) (v 1) (v 2) := by
  classical
  have hs3 : ({v 0, v 1, v 2} : Finset _) ∈ T.faces := by
    convert hs using 1
    ext x
    simp [Fin.exists_fin_succ, eq_comm]
  have harea := hst.area_ne_zero (hv.ne (by decide)) (hv.ne (by decide)) (hv.ne (by decide)) hs3
  set A' := planeFrame (p (v 1) - p (v 0)) (p (v 2) - p (v 0)) with hA'def
  have hA' : LinearMap.det A'.toLinearMap = area p (v 0) (v 1) (v 2) := det_planeFrame _ _
  have hA0 : LinearMap.det A'.toLinearMap ≠ 0 := by rw [hA']; exact harea
  obtain ⟨Ae, hAe⟩ : ∃ Ae : ℂ ≃L[ℝ] ℂ, ∀ z, Ae z = A' z :=
    ⟨(LinearMap.equivOfDetNeZero A'.toLinearMap hA0).toContinuousLinearEquiv, fun _ => rfl⟩
  set A : ℂ → ℂ := fun z => p (v 0) + Ae z with hAdef
  have hΦ : (fun t : openSimplex 2 =>
      ∑ w, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) w • p w) =
      fun t : openSimplex 2 => A (planeToComplex t.1) := funext fun t => by
    rw [sum_barycentric_eq hv, hAdef, ← hA'def]
    simp only [hAe]
  have hAo : IsOpenMap fun t : openSimplex 2 => A (planeToComplex t.1) :=
    ((Homeomorph.addLeft (p (v 0))).isOpenMap.comp Ae.toHomeomorph.isOpenMap).comp
      (planeToComplex.toHomeomorph.isOpenMap.comp (openSimplex 2).isOpen.isOpenMap_subtype_val)
  have hO := openTriangle_eq_range (p := p) hv hs
  rw [hΦ] at hO
  have hcont : Continuous fun t : openSimplex 2 => A (planeToComplex t.1) := by fun_prop
  have : PreconnectedSpace (openSimplex 2) :=
    Subtype.preconnectedSpace isPreconnected_openSimplex
  refine ⟨?_, ?_, fun t => A (planeToComplex t.1), hO.symm, ?_, ?_⟩
  · rw [hO]; exact hAo.isOpen_range
  · rw [hO]; exact isPreconnected_range hcont
  · intro t
    simp only [sum_barycentric_eq hv, hAdef, hAe]
    rfl
  intro k G hG t L hL
  let B : ℂ → EuclideanSpace ℝ (Fin 2) := fun z => planeToComplex.symm (Ae.symm (z - p (v 0)))
  have hBA : ∀ u, B (A (planeToComplex u)) = u := fun u => by simp [B, hAdef]
  let M := L.comp ((planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
    (Ae.symm : ℂ →L[ℝ] ℂ))
  let N := (planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (Ae.symm : ℂ →L[ℝ] ℂ)
  have hB : HasFDerivAt B N (A (planeToComplex t.1)) := by
    have h1 := N.hasFDerivAt (x := A (planeToComplex t.1))
    have h2 : B = fun z => N z - N (p (v 0)) := funext fun z => by simp [B, N]
    rw [h2]
    exact h1.sub_const _
  refine ⟨M, ?_, ?_⟩
  · have hL' : HasFDerivAt G L (B (A (planeToComplex t.1))) := by rw [hBA]; exact hL
    refine (hL'.comp _ hB).congr_of_eventuallyEq ?_
    filter_upwards [hAo.isOpen_range.mem_nhds (mem_range_self t)] with z hz
    obtain ⟨u, rfl⟩ := hz
    rw [Function.comp_apply, hBA, hG]
  · rw [← hA', ← LinearMap.det_comp, ← LinearMap.det_conj (M.toLinearMap ∘ₗ A'.toLinearMap)
      planeToComplex.symm.toLinearEquiv]
    congr 1
    ext x
    simp [M, ← hAe]

/-- **One sign.**  An injective map with regular open triangles of a straight surface whose
vertices are linked by edges has derivatives of one sign. -/
theorem IsStraight.exists_sign (hst : IsStraight T p)
    (hlink : ∀ u x, ReflTransGen (fun a b => {a, b} ∈ T.faces) u x) {k : ℂ → ℂ}
    (hkc : ContinuousOn k (range fun y : T.complex.stdRealization =>
      ∑ v, (y : Fin T.numVertices → ℝ) v • p v))
    (hki : InjOn k (range fun y : T.complex.stdRealization =>
      ∑ v, (y : Fin T.numVertices → ℝ) v • p v))
    (hdet : ∀ v : Fin 3 → Fin T.numVertices, Injective v → Finset.univ.image v ∈ T.faces →
      ∀ z ∈ openTriangle T p (Finset.univ.image v), ∃ M : ℂ →L[ℝ] ℂ,
        HasFDerivAt k M z ∧ LinearMap.det M.toLinearMap ≠ 0) :
    ∃ ε : ℝ, ε ≠ 0 ∧ ∀ v : Fin 3 → Fin T.numVertices, Injective v →
      Finset.univ.image v ∈ T.faces → ∀ z ∈ openTriangle T p (Finset.univ.image v),
        ∀ M : ℂ →L[ℝ] ℂ, HasFDerivAt k M z → LinearMap.det M.toLinearMap ≠ 0 →
          (0 < LinearMap.det M.toLinearMap ↔ 0 < ε) := by
  classical
  set Λ := fun y : T.complex.stdRealization => ∑ v, (y : Fin T.numVertices → ℝ) v • p v with hΛdef
  let Pos : Finset (Fin T.numVertices) → Prop := fun t =>
    ∃ z ∈ openTriangle T p t, ∃ M : ℂ →L[ℝ] ℂ, HasFDerivAt k M z ∧ 0 < LinearMap.det M.toLinearMap
  have hsign : ∀ {B : Set ℂ}, IsOpen B → IsPreconnected B → B ⊆ range Λ →
      ∀ {z z'}, z ∈ B → z' ∈ B → ∀ {M M' : ℂ →L[ℝ] ℂ}, HasFDerivAt k M z → HasFDerivAt k M' z' →
        LinearMap.det M.toLinearMap ≠ 0 → LinearMap.det M'.toLinearMap ≠ 0 →
          (0 < LinearMap.det M.toLinearMap ↔ 0 < LinearMap.det M'.toLinearMap) :=
    fun {_} hBo hBc hBs {_ _} hz hz' {_ _} hM hM' h0 h0' =>
      ShortProofs.TuraevViroExtended.det_pos_iff_of_injOn Complex.finrank_real_complex.ge hBo hBc
        (hkc.mono hBs) (hki.mono hBs) hz hz' hM hM' h0 h0'
  have hposiff : ∀ v : Fin 3 → Fin T.numVertices, Injective v → Finset.univ.image v ∈ T.faces →
      ∀ z ∈ openTriangle T p (Finset.univ.image v), ∀ M : ℂ →L[ℝ] ℂ, HasFDerivAt k M z →
        LinearMap.det M.toLinearMap ≠ 0 →
          (0 < LinearMap.det M.toLinearMap ↔ Pos (Finset.univ.image v)) := by
    intro v hv hs z hz M hM h0
    obtain ⟨ho, hc', -⟩ := hst.exists_frame hv hs
    exact ⟨fun hp => ⟨z, hz, M, hM, hp⟩, fun ⟨z', hz', M', hM', hp⟩ =>
      (hsign ho hc' (image_subset_range _ _) hz' hz hM' hM hp.ne' h0).1 hp⟩
  have hv3 : ∀ {a b c : Fin T.numVertices}, a ≠ b → a ≠ c → b ≠ c →
      Injective ![a, b, c] ∧ Finset.univ.image ![a, b, c] = {a, b, c} := injective_vecCons_three
  have hadj : ∀ {u w a b : Fin T.numVertices}, u ≠ w → a ≠ u → a ≠ w → b ≠ u → b ≠ w →
      {a, u, w} ∈ T.faces → {b, u, w} ∈ T.faces → (Pos {a, u, w} ↔ Pos {b, u, w}) := by
    intro u w a b huw hau haw hbu hbw ha hb
    by_cases hab : a = b
    · rw [hab]
    have hcoh := hst.isCoherent (ε := 1) one_ne_zero
    have ha' : {u, w, a} ∈ T.faces := by
      convert ha using 1; ext; simp; tauto
    have hb' : {u, w, b} ∈ T.faces := by
      convert hb using 1; ext; simp; tauto
    set m : ℂ := (1 / 2 : ℝ) • p u + (1 / 2 : ℝ) • p w
    have hm : m ∈ interior (range Λ) := by
      rcases hcoh.positive u w a huw hau.symm haw.symm ha' with h1 | h1 <;>
        rcases hcoh.positive u w b huw hbu.symm hbw.symm hb' with h2 | h2
      · exact absurd (hcoh.unique _ _ _ _ h1 h2) hab
      · exact hst.middle_mem_interior h1 (hcoh.rotate _ _ _ (hcoh.rotate _ _ _ h2))
      · exact hst.middle_mem_interior h2 (hcoh.rotate _ _ _ (hcoh.rotate _ _ _ h1))
      · exact absurd (hcoh.unique _ _ _ _ (hcoh.rotate _ _ _ (hcoh.rotate _ _ _ h1))
          (hcoh.rotate _ _ _ (hcoh.rotate _ _ _ h2))) hab
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hm)
    -- points of both triangles near the middle
    have hnear : ∀ x, x ≠ u → x ≠ w → {x, u, w} ∈ T.faces →
        ∃ z ∈ Metric.ball m r, z ∈ openTriangle T p {x, u, w} := by
      intro x hxu hxw hx
      let γ : ℝ → ℂ := fun τ => ((1 - τ) / 2) • p u + ((1 - τ) / 2) • p w + τ • p x
      have hγc : ContinuousAt γ 0 := (by fun_prop : Continuous γ).continuousAt
      obtain ⟨δ, hδ, hδb⟩ := Metric.continuousAt_iff.1 hγc r hr
      set τ := min (δ / 2) (1 / 2)
      have hτ0 : 0 < τ := lt_min (by linarith) (by norm_num)
      have hτ1 : τ ≤ 1 / 2 := min_le_right _ _
      refine ⟨γ τ, ?_, ?_⟩
      · have : γ 0 = m := by simp [γ, m]
        rw [Metric.mem_ball, ← this]
        refine hδb ?_
        rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos hτ0]
        exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
      · have hmem := IsStraight.mem_face_three (T := T) (a := x) (b := u) (c := w) hτ0.le
          (show 0 ≤ (1 - τ) / 2 by linarith) (show 0 ≤ (1 - τ) / 2 by linarith) (by ring)
        refine ⟨⟨_, closedFace_subset_realization T.complex hx hmem⟩, ⟨hmem, fun v hv => ?_⟩, ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;>
            simp [hxu, hxw, huw, hxu.symm, hxw.symm, huw.symm] <;> linarith
        · simp only [IsStraight.sum_eq_three, γ]
          abel
    obtain ⟨za, hza, hzaO⟩ := hnear a hau haw ha
    obtain ⟨zb, hzb, hzbO⟩ := hnear b hbu hbw hb
    obtain ⟨hia, hea⟩ := hv3 hau haw huw
    obtain ⟨hib, heb⟩ := hv3 hbu hbw huw
    obtain ⟨Ma, hMa, ha0⟩ := hdet _ hia (hea.symm ▸ ha) za (hea.symm ▸ hzaO)
    obtain ⟨Mb, hMb, hb0⟩ := hdet _ hib (heb.symm ▸ hb) zb (heb.symm ▸ hzbO)
    rw [← hea, ← heb, ← hposiff _ hia (hea.symm ▸ ha) za (hea.symm ▸ hzaO) Ma hMa ha0,
      ← hposiff _ hib (heb.symm ▸ hb) zb (heb.symm ▸ hzbO) Mb hMb hb0]
    exact hsign Metric.isOpen_ball (convex_ball m r).isPreconnected
      (hball.trans interior_subset) hza hzb hMa hMb ha0 hb0
  have hall : ∀ s t, s ∈ T.faces → t ∈ T.faces → s.card = 3 → t.card = 3 → Pos s → Pos t := by
    intro s t hs ht hs3 ht3 hp
    obtain ⟨w, hw⟩ := T.nonempty_of_mem s hs
    obtain ⟨w', hw'⟩ := T.nonempty_of_mem t ht
    have hstep : ∀ x, ReflTransGen (fun a b => {a, b} ∈ T.faces) w x →
        ∀ t, t ∈ T.faces → t.card = 3 → x ∈ t → Pos t := by
      intro x hx
      induction hx with
      | refl =>
        exact fun t ht ht3 hwt => hst.joined w Pos
          (fun u a b h1 h2 h3 h4 h5 h6 h7 => hadj h1 h2 h3 h4 h5 h6 h7) hs ht hs3 ht3 hw hwt hp
      | @tail a b _ hab ih =>
        intro t ht ht3 hbt
        by_cases he : a = b
        · exact ih t ht ht3 (he ▸ hbt)
        obtain ⟨x, hxa, hxb, hf⟩ := hst.exists_triangle_of_edge he hab
        have h3 : ({a, b, x} : Finset _).card = 3 :=
          Finset.card_eq_three.2 ⟨a, b, x, he, hxa.symm, hxb.symm, rfl⟩
        exact hst.joined b Pos (fun u a b h1 h2 h3 h4 h5 h6 h7 => hadj h1 h2 h3 h4 h5 h6 h7)
          hf ht h3 ht3 (by simp) hbt (ih _ hf h3 (by simp))
    exact hstep w' (hlink w w') t ht ht3 hw'
  obtain ⟨ε, hε, hεP⟩ : ∃ ε : ℝ, ε ≠ 0 ∧ ∀ t ∈ T.faces, t.card = 3 → (0 < ε ↔ Pos t) := by
    by_cases hex : ∃ t ∈ T.faces, t.card = 3 ∧ Pos t
    · obtain ⟨s, hs, hs3, hp⟩ := hex
      exact ⟨1, one_ne_zero, fun t ht ht3 => iff_of_true one_pos (hall s t hs ht hs3 ht3 hp)⟩
    · exact ⟨-1, by norm_num, fun t ht ht3 =>
        iff_of_false (by norm_num) fun hp => hex ⟨t, ht, ht3, hp⟩⟩
  exact ⟨ε, hε, fun v hv hs z hz M hM h0 => (hposiff v hv hs z hz M hM h0).trans
    (hεP _ hs (by rw [Finset.card_image_of_injective _ hv]; rfl)).symm⟩

end Straight

variable {N : BordismB.ClosedOrientedManifold 1}
  {S : BordismB (BordismB.ClosedOrientedManifold.empty 1) N}

/-- The points of the surface that are not inner are on the circles. -/
theorem exists_circlePoint_of_not_isInteriorPoint {x : S.carrier}
    (hx : ¬ (𝓡∂ 2).IsInteriorPoint x) : ∃ y, x = S.outCollar (⟨0, le_rfl⟩, y) := by
  have hb : x ∈ (𝓡∂ 2).boundary S.carrier :=
    (ModelWithCorners.isInteriorPoint_or_isBoundaryPoint x).resolve_left hx
  rw [S.boundary_eq] at hb
  rcases hb with ⟨⟨t, e⟩, -⟩ | ⟨⟨t, y⟩, ht, rfl⟩
  · exact (e : Empty).elim
  · exact ⟨y, by rw [show t = ⟨0, le_rfl⟩ from Subtype.ext (PiLp.ext fun i => by
      rw [Subsingleton.elim i 0]; simpa using ht)]⟩

theorem not_isInteriorPoint_circlePoint (y : N.carrier) :
    ¬ (𝓡∂ 2).IsInteriorPoint (S.outCollar (⟨0, le_rfl⟩, y)) := fun h => by
  have hb : S.outCollar (⟨0, le_rfl⟩, y) ∈ (𝓡∂ 2).boundary S.carrier := by
    rw [S.boundary_eq]
    exact Or.inr ⟨_, rfl, rfl⟩
  exact ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hb) h

/-- **The extended surface.** -/
theorem exists_surface_of_straight [PreconnectedSpace S.carrier]
    {j : S.carrier → EuclideanSpace ℝ (Fin 2)} (hj : ContMDiff (𝓡∂ 2) (𝓡 2) 1 j)
    (hji : Injective j) (hpres : S.orientation.Preserves (Orientation.euclidean 2) j)
    (T : TriangulationB S.carrier) (p : Fin T.numVertices → ℂ)
    (h : EuclideanSpace ℝ (Fin 2) ≃ₜ ℂ)
    (hΛ : ∀ y, h (j (T.toHomeomorph y)) = ∑ v, (y : Fin T.numVertices → ℝ) v • p v)
    (hcard : ∀ s ∈ T.faces, s.card ≤ 3)
    {ι : Type} [TopologicalSpace ι] [DiscreteTopology ι] {c : N.carrier → ι} (hc : Continuous c)
    (hconn : ∀ i, _root_.IsPreconnected (c ⁻¹' {i})) {q : ι → N.carrier} (hcq : ∀ i, c (q i) = i)
    (mk : ι → Fin T.numVertices)
    (hmk : ∀ i, T.toHomeomorph (T.complex.vertex (mk i)) = S.outCollar (⟨0, le_rfl⟩, q i))
    (hC : ∀ s ∈ T.faces, ContDiffOn ℝ 1 (planeToComplex ∘ h.symm)
      (convexHull ℝ (p '' (s : Set (Fin T.numVertices)))))
    {κ₀ : NNReal} (hA : AntilipschitzWith κ₀ (planeToComplex ∘ h.symm)) :
    ∃ U : SurfaceTriangulation false S q, U.triangulation = T ∧ IsStraight T p ∧
      ((∀ z, IsOrientationPreservingAt (planeToComplex ∘ h.symm) z) →
        ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces →
          (T.IsPositiveOrdering S.orientation ![a, b, c] ↔ 0 < area p a b c)) := by
  classical
  let pc := planeToComplex
  let K := T.complex.stdRealization
  have hKc : CompactSpace T.complex.stdRealization :=
    isCompact_iff_compactSpace.1 (isCompact_realization T.complex)
  set Λ : T.complex.stdRealization → ℂ := fun y => ∑ v, (y : Fin T.numVertices → ℝ) v • p v with hΛdef
  have hΛh : Λ = h ∘ j ∘ T.toHomeomorph := funext fun y => (hΛ y).symm
  have hΛi : Injective Λ := hΛh ▸ h.injective.comp (hji.comp T.toHomeomorph.injective)
  have hΛc : Continuous Λ := hΛh ▸ h.continuous.comp (hj.continuous.comp T.toHomeomorph.continuous)
  have hst : IsStraight T p := by
    refine ⟨hcard, fun y y' he => hΛi he, fun x U hU => ?_⟩
    obtain ⟨V, hV, hVU, hVc, z, hz, hzne⟩ := exists_preconnected_punctured
      (T.toHomeomorph x) (T.toHomeomorph.isOpenMap.image_mem_nhds hU)
    refine ⟨T.toHomeomorph ⁻¹' V, T.toHomeomorph.continuous.continuousAt.preimage_mem_nhds hV,
      fun y hy => ?_, ?_, T.toHomeomorph.symm z, by simpa using hz,
      fun e' => hzne ((T.toHomeomorph.symm_apply_eq).1 e')⟩
    · obtain ⟨y', hy', he⟩ := hVU hy
      exact T.toHomeomorph.injective he ▸ hy'
    · have : T.toHomeomorph ⁻¹' V \ {x} = T.toHomeomorph.symm '' (V \ {T.toHomeomorph x}) := by
        ext y
        simp [T.toHomeomorph.image_symm, T.toHomeomorph.injective.eq_iff]
      rw [this]
      exact hVc.image _ T.toHomeomorph.symm.continuous.continuousOn
  have hjc := hj.continuous
  have hint : ∀ y : K, (𝓡∂ 2).IsInteriorPoint (T.toHomeomorph y) ↔ Λ y ∈ interior (range Λ) := by
    intro y
    rw [isInteriorPoint_iff_mem_interior_range hjc hji]
    have : range Λ = h '' range j := by
      rw [hΛh, range_comp, T.toHomeomorph.surjective.range_comp]
    rw [this, ← h.image_interior, hΛh]
    exact (h.injective.mem_set_image).symm
  -- the plane read in the plane
  let k : ℂ → ℂ := pc ∘ h.symm
  have hkc : Continuous k := pc.continuous.comp h.symm.continuous
  have hki : Injective k := pc.injective.comp h.symm.injective
  have hk : ∀ y, k (Λ y) = pc (j (T.toHomeomorph y)) := fun y =>
    congrArg pc (h.symm_apply_eq.2 (hΛ y).symm)
  have hdet : ∀ v : Fin 3 → Fin T.numVertices, Injective v → Finset.univ.image v ∈ T.faces →
      ∀ z ∈ openTriangle T p (Finset.univ.image v), ∃ M : ℂ →L[ℝ] ℂ,
        HasFDerivAt k M z ∧ LinearMap.det M.toLinearMap ≠ 0 := by
    intro v hv hs z hz
    obtain ⟨ho, -, -⟩ := hst.exists_frame hv hs
    have hsub : openTriangle T p (Finset.univ.image v) ⊆
        convexHull ℝ (p '' (Finset.univ.image v : Finset _)) := by
      rintro _ ⟨y, ⟨hy, -⟩, rfl⟩
      show ∑ w, (y : Fin T.numVertices → ℝ) w • p w ∈ _
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image v)) fun w _ hw => by
        rw [hy.2 w hw, zero_smul]]
      refine (convex_convexHull ℝ _).sum_mem (fun w _ => hy.1.1 w) ?_
        fun w hw => subset_convexHull ℝ _ (mem_image_of_mem p (Finset.mem_coe.2 hw))
      rw [← hy.1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun w _ hw => hy.2 w hw
    have hM : HasFDerivAt k (fderiv ℝ k z) z := (((hC _ hs).contDiffAt
      (Filter.mem_of_superset (ho.mem_nhds hz) hsub)).differentiableAt one_ne_zero).hasFDerivAt
    refine ⟨_, hM, fun h0 => ?_⟩
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1
      (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0)
    refine hu0 (sub_eq_zero.1 ?_)
    simpa using eq_of_hasFDerivWithinAt_eq_zero hA (Λ := ContinuousLinearMap.id ℝ ℂ) convex_univ
      (y := z) (z := u) (z' := 0) trivial trivial trivial
      (show HasFDerivWithinAt (k ∘ ContinuousLinearMap.id ℝ ℂ) (fderiv ℝ k z) univ z from
        hM.hasFDerivWithinAt) (by simpa using hu)
  obtain ⟨ε, hε, hεsign⟩ := hst.exists_sign (fun u x => reflTransGen_of_colour_eq T
    (c := fun _ : S.carrier => ()) (fun _ => by simpa using isPreconnected_univ) rfl) hkc.continuousOn hki.injOn hdet
  have hv3 : ∀ {a b c : Fin T.numVertices}, a ≠ b → a ≠ c → b ≠ c →
      Injective ![a, b, c] ∧ Finset.univ.image ![a, b, c] = {a, b, c} := injective_vecCons_three
  -- the positive orderings
  have hpos : ∀ v : Fin 3 → Fin T.numVertices,
      T.IsPositiveOrdering S.orientation v ↔ v ∈ areaOrderings T p ε := by
    intro v
    by_cases hvs : Injective v ∧ Finset.univ.image v ∈ T.faces
    swap
    · exact iff_of_false (fun ⟨h1, h2, _⟩ => hvs ⟨h1, h2⟩) fun h' => hvs ⟨h'.1, h'.2.1⟩
    obtain ⟨hv, hs⟩ := hvs
    obtain ⟨-, -, Φ, hΦ, hΦe, hder⟩ := hst.exists_frame hv hs
    have hy : ∀ t : openSimplex 2, (stdSimplex.map v (barycentric t) : Fin T.numVertices → ℝ) ∈ K :=
      fun t => T.complex.map_mem_realization v hs
        (fun k => Finset.mem_image_of_mem v (Finset.mem_univ k)) _
    let F : openSimplex 2 → S.carrier := fun t => T.toHomeomorph ⟨_, hy t⟩
    let Aff : EuclideanSpace ℝ (Fin 2) → ℂ := fun t =>
      p (v 0) + planeFrame (p (v 1) - p (v 0)) (p (v 2) - p (v 0)) (pc t)
    let G : EuclideanSpace ℝ (Fin 2) → ℂ := k ∘ Aff
    have hΦA : ∀ t, Φ t = Aff t.1 := fun t => (hΦe t).trans (sum_barycentric_eq hv p t)
    have hG : ∀ t : openSimplex 2, G t = pc (j (F t)) := fun t => by
      show k (Aff t.1) = _
      rw [← hΦA, hΦe]
      exact hk ⟨_, hy t⟩
    have hFc : Continuous F := T.toHomeomorph.continuous.comp (
      (Continuous.subtype_mk (continuous_subtype_val.comp ((stdSimplex.continuous_map v).comp (by
        refine Continuous.subtype_mk ?_ _
        exact continuous_pi (Fin.cases (by simp; fun_prop) fun i => by simp; fun_prop)))) _))
    have hFi : Injective F := fun t t' he => by
      have h1 := congrArg Subtype.val (T.toHomeomorph.injective he)
      refine Subtype.ext (PiLp.ext fun i => ?_)
      have h2 := congrFun h1 (v i.succ)
      simp only [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply] at h2
      have hfl : (Finset.univ.filter fun l => v l = v i.succ) = {i.succ} := by
        ext l; simp [hv.eq_iff]
      rw [hfl, Finset.sum_singleton, Finset.sum_singleton] at h2
      exact h2
    have hGF : ∀ t : openSimplex 2, j (F t) = (pc.symm ∘ G) t.1 := fun t => by
      simp [hG]
    choose M hM hM0 using fun t : openSimplex 2 => hdet v hv hs (Φ t) (hΦ ▸ mem_range_self t)
    let L : openSimplex 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun t =>
      (M t).comp ((planeFrame (p (v 1) - p (v 0)) (p (v 2) - p (v 0))).comp
        (pc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ))
    have hL : ∀ t : openSimplex 2, HasFDerivAt G (L t) t.1 := fun t =>
      (hΦA t ▸ hM t).comp _ ((((planeFrame _ _).comp
        (pc : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)).hasFDerivAt).const_add _)
    let L' : openSimplex 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := fun t =>
      (pc.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp (L t)
    have hP := preserves_iff_det_pos hj hpres hFc hFi hGF (L := L')
      fun t => (pc.symm.toContinuousLinearEquiv.hasFDerivAt).comp _ (hL t)
    have hsgn : ∀ t, (0 < LinearMap.det (L' t).toLinearMap ↔
        0 < ε * area p (v 0) (v 1) (v 2)) := by
      intro t
      obtain ⟨M', hM', hdeq⟩ := hder k G (fun t => by rw [hΦA]; rfl) t (L t) (hL t)
      have hz : Φ t ∈ openTriangle T p (Finset.univ.image v) := hΦ ▸ mem_range_self t
      have he : LinearMap.det (L' t).toLinearMap =
          LinearMap.det M'.toLinearMap * area p (v 0) (v 1) (v 2) := hdeq
      rw [he]
      have hM'0 : LinearMap.det M'.toLinearMap ≠ 0 := hM'.unique (hM t) ▸ hM0 t
      have hiff := hεsign v hv hs _ hz M' hM' hM'0
      rcases hε.lt_or_gt with he' | he'
      · have : LinearMap.det M'.toLinearMap < 0 :=
          hM'0.lt_or_gt.resolve_right fun h => (hiff.1 h).not_gt he'
        rw [← neg_mul_neg, mul_pos_iff_of_pos_left (neg_pos.2 this), ← neg_mul_neg ε,
          mul_pos_iff_of_pos_left (neg_pos.2 he')]
      · rw [mul_pos_iff_of_pos_left (hiff.2 he'), mul_pos_iff_of_pos_left he']
    have t₀ : openSimplex 2 :=
      ⟨WithLp.toLp 2 fun _ => 1 / 4, fun i => by norm_num, by norm_num [Fin.sum_univ_two]⟩
    constructor
    · rintro ⟨-, _, F', hF', hpF⟩
      rw [show F' = F from funext hF'] at hpF
      exact ⟨hv, hs, (hsgn t₀).1 (hP.1 hpF t₀)⟩
    · rintro ⟨-, -, ha⟩
      exact ⟨hv, hs, F, fun t => rfl, hP.2 fun t => (hsgn t).2 ha⟩
  -- the circles
  have hcoh := hst.isCoherent hε
  have hmid : ∀ a b : Fin T.numVertices, a ≠ b →
      ∀ z : K, (z : Fin T.numVertices → ℝ) = Pi.single a (1 / 2) + Pi.single b (1 / 2) →
      Λ z = (1 / 2 : ℝ) • p a + (1 / 2 : ℝ) • p b := fun a b _ z hz => by
    show ∑ v, (z : Fin T.numVertices → ℝ) v • p v = _
    rw [hz]
    simp [Finset.sum_add_distrib, add_smul, Pi.single_apply, ite_smul]
  obtain ⟨D⟩ := nonempty_discClosure_of_circles (S := S) hcard hcoh
    (fun d hd => by
      have hz : (Pi.single d.1.1 (1 / 2) + Pi.single d.1.2 (1 / 2) : Fin T.numVertices → ℝ) ∈ K := by
        refine closedFace_subset_realization T.complex d.2.2 ⟨⟨fun v => ?_, ?_⟩, fun v hv => ?_⟩
        · simp only [Pi.add_apply, Pi.single_apply]; split_ifs <;> norm_num
        · simp [Finset.sum_add_distrib]; norm_num
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [hv.1, hv.2]
      refine ⟨⟨_, hz⟩, by simp [d.2.1], by simp [d.2.1.symm],
        exists_circlePoint_of_not_isInteriorPoint fun hi => ?_⟩
      rw [hint, hmid _ _ d.2.1 _ rfl] at hi
      obtain ⟨c, hc⟩ := hst.exists_mem_of_mem_interior hε d.2.1 d.2.2 hi
      exact hd c hc)
    (fun d z hz ⟨y, hy⟩ => by
      by_contra hno
      simp only [IsFree, not_or, not_forall, not_not] at hno
      obtain ⟨⟨c, hc⟩, c', hc'⟩ := hno
      refine not_isInteriorPoint_circlePoint (S := S) y (hy ▸ (hint z).2 ?_)
      rw [hmid _ _ d.2.1 _ hz]
      exact hst.middle_mem_interior hc hc')
    hc hconn hcq mk hmk
  have hset : {v : Fin (2 + 1) → Fin T.numVertices |
      T.IsPositiveOrdering (orientBy false S.orientation) v} = areaOrderings T p ε := Set.ext hpos
  have hsign : (∀ z, IsOrientationPreservingAt k z) →
      ∀ a b c, a ≠ b → a ≠ c → b ≠ c → {a, b, c} ∈ T.faces → 0 < ε := by
    intro hor a b c h1 h2 h3 hf
    obtain ⟨hi, he⟩ := hv3 h1 h2 h3
    obtain ⟨-, -, Φ, hΦ, -⟩ := hst.exists_frame hi (he.symm ▸ hf)
    let t₀ : openSimplex 2 :=
      ⟨WithLp.toLp 2 fun _ => 1 / 4, fun i => by norm_num, by norm_num [Fin.sum_univ_two]⟩
    have hz : Φ t₀ ∈ openTriangle T p (Finset.univ.image ![a, b, c]) := hΦ ▸ mem_range_self t₀
    obtain ⟨M, hM, h0⟩ := hdet _ hi (he.symm ▸ hf) _ hz
    exact (hεsign _ hi (he.symm ▸ hf) _ hz M hM h0).1 (h0.lt_or_gt.resolve_left fun hneg =>
      not_isOrientationPreservingAt_of_hasFDerivAt_of_det_neg hM hneg (hor _))
  refine ⟨⟨T, fun s hs => ?_, mk, fun i => ?_, hset.symm ▸ D⟩, rfl,
    hst, fun hor a b c h1 h2 h3 hf => (hpos _).trans (mem_areaOrderings.trans ?_)⟩
  pick_goal 3
  · rw [mul_pos_iff_of_pos_left (hsign hor a b c h1 h2 h3 hf)]
    exact ⟨fun h => h.2.2.2.2, fun h => ⟨h1, h2, h3, hf, h⟩⟩
  · refine ⟨hcard s hs, fun h3 => ?_⟩
    obtain ⟨a, b, c, h1, h2, h3', rfl⟩ := Finset.card_eq_three.1 h3
    rcases hcoh.positive a b c h1 h2 h3' hs with h' | h'
    · exact ⟨_, (hv3 h1 h2 h3').2, (hpos _).2 h'⟩
    · exact ⟨_, (hv3 h2 h1 h3'.symm).2.trans (by rw [Finset.pair_comm c b]), (hpos _).2 h'⟩
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      show T.toHomeomorph y = _
      rw [← hmk]
      refine congrArg T.toHomeomorph (Subtype.ext (funext fun v => ?_))
      rw [vertex_apply]
      split_ifs with hv
      · subst hv
        have := hy.1.2
        rwa [Fintype.sum_eq_single (mk i) fun w hw => hy.2 w (by simpa using hw)] at this
      · exact hy.2 v (by simpa using hv)
    · rintro _ rfl
      exact ⟨T.complex.vertex (mk i), by
        show ((T.complex.vertex (mk i)).1 : Fin T.numVertices → ℝ) ∈ closedFace _
        rw [coe_vertex]; exact single_mem_closedFace (Finset.mem_singleton_self _), hmk i⟩

end TuraevViro.Surfaces
