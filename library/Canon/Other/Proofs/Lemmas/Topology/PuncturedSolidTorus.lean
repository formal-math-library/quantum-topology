import Canon.Other.Proofs.Lemmas.Topology.CircleHom
import Canon.Other.Proofs.Lemmas.Topology.FirstCohomologyUnion
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Classes on a solid torus with the core removed

A homomorphism to `ℤ/2` on the first homology of an open solid torus without its core extends to
the solid torus just when it kills the circles of the discs, and then in one way.

## Main results

* `Canon.existsUnique_hom_solidTorus`
-/

noncomputable section

open Set Metric

namespace Canon

variable {Y : Type} [TopologicalSpace Y] {V W : Set Y}

private lemma homotopic_const_of_joined {X Z : Type} [TopologicalSpace X] [TopologicalSpace Z]
    {a b : Z} (h : Joined a b) :
    (ContinuousMap.const X a).Homotopic (ContinuousMap.const X b) :=
  ⟨⟨⟨fun y => h.somePath y.1, by fun_prop⟩, fun _ => h.somePath.source, fun _ => h.somePath.target⟩⟩

/-- A homomorphism modulo two on the punctured solid torus that vanishes on the circle of a disc
extends to the solid torus in exactly one way. -/
theorem existsUnique_hom_solidTorus (hWV : W ⊆ V) (Φ : Circle × ↥(ball (0 : ℂ) 1) ≃ₜ V)
    (hW : ∀ p, (Φ p).1 ∈ W ↔ (p.2 : ℂ) ≠ 0) (δ : singularHomology 1 W →+ ZMod 2) {r : ℝ}
    (hr : 0 < r) (hr1 : r < 1) (m : C(Circle, W))
    (hm : ∀ z : Circle, ∃ h, (m z).1 = (Φ (1, ⟨(r : ℂ) * z, h⟩)).1)
    (h0 : δ (closedCurveClass m) = 0) :
    ∃! β : singularHomology 1 V →+ ZMod 2, restrictHom hWV β = δ := by
  let B : Set ℂ := ball 0 1 \ {0}
  let P : C(Circle × ↥B, W) := ⟨fun p => ⟨(Φ (p.1, ⟨p.2.1, p.2.2.1⟩)).1,
    (hW _).2 fun h => p.2.2.2 h⟩, by fun_prop⟩
  have hrz : ∀ z : Circle, (r : ℂ) * z ∈ B := fun z => by
    refine ⟨by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le,
      Circle.norm_coe, mul_one]; exact hr1, fun h => ?_⟩
    simp [hr.ne'] at h
  let circ : C(Circle, ↥B) := ⟨fun z => ⟨(r : ℂ) * z, hrz z⟩, by fun_prop⟩
  have hn : ∀ w : ↥B, (‖w.1‖⁻¹ : ℝ) • w.1 ∈ Submonoid.unitSphere ℂ := fun w => by
    refine mem_sphere_zero_iff_norm.2 ?_
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀]
    exact norm_ne_zero_iff.2 fun h => w.2.2 h
  let nrm : C(↥B, Circle) := ⟨fun w => ⟨_, hn w⟩,
    Continuous.subtype_mk ((continuous_subtype_val.norm.inv₀ fun w h => w.2.2
      (norm_eq_zero.1 h)).smul continuous_subtype_val) hn⟩
  have hretract : (ContinuousMap.id ↥B).Homotopic (circ.comp nrm) := by
    have hmem : ∀ p : unitInterval × ↥B,
        ((1 - (p.1 : ℝ)) + p.1 * r * ‖p.2.1‖⁻¹) • p.2.1 ∈ B := fun ⟨s, w⟩ => by
      have hw : 0 < ‖w.1‖ := norm_pos_iff.2 fun h => w.2.2 h
      have hw1 : ‖w.1‖ < 1 := by simpa using w.2.1
      have hs := s.2.1
      have hs1 := s.2.2
      have h2 : 0 ≤ (s : ℝ) * r * ‖w.1‖⁻¹ := by positivity
      have hpos : 0 < (1 - (s : ℝ)) + s * r * ‖w.1‖⁻¹ := by
        rcases hs.eq_or_lt with h | h
        · rw [← h]; simp
        · have : 0 < (s : ℝ) * r * ‖w.1‖⁻¹ := by positivity
          linarith
      refine ⟨?_, fun h => ?_⟩
      · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hpos.le, add_mul, mul_assoc,
          inv_mul_cancel₀ hw.ne', mul_one]
        rcases hs.eq_or_lt with h | h
        · rw [← h]; simpa using hw1
        · nlinarith
      · rw [mem_singleton_iff, smul_eq_zero] at h
        exact h.elim hpos.ne' fun h => w.2.2 h
    refine ⟨⟨⟨fun p => ⟨_, hmem p⟩, Continuous.subtype_mk ?_ hmem⟩, fun w => ?_, fun w => ?_⟩⟩
    · exact ((by fun_prop : Continuous fun p : unitInterval × ↥B => (1 - (p.1 : ℝ))).add
        ((by fun_prop : Continuous fun p : unitInterval × ↥B => (p.1 : ℝ) * r).mul
          ((continuous_subtype_val.comp continuous_snd).norm.inv₀ fun p h =>
            p.2.2.2 (norm_eq_zero.1 h)))).smul (continuous_subtype_val.comp continuous_snd)
    · exact Subtype.ext (by simp)
    · refine Subtype.ext ?_
      show ((1 - ((1 : unitInterval) : ℝ)) + ((1 : unitInterval) : ℝ) * r * ‖w.1‖⁻¹) • w.1 =
        (r : ℂ) * ((‖w.1‖⁻¹ : ℝ) • w.1)
      simp [Complex.real_smul]
      ring
  let L : C(Circle, W) := P.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (circ 1)))
  set k := δ (closedCurveClass L) with hk
  let ρ : C(V, Circle) := ⟨fun v => (Φ.symm v).1, by fun_prop⟩
  let β : singularHomology 1 V →+ ZMod 2 :=
    ((zmultiplesHom (ZMod 2) k).comp GreatCircle.winding).comp (singularHomologyMap 1 ρ)
  have hB : PathConnectedSpace ↥B := by
    have : PathConnectedSpace ↥(Ioo (0 : ℝ) 1) := isPathConnected_iff_pathConnectedSpace.1
      ((convex_Ioo 0 1).isPathConnected (nonempty_Ioo.2 one_pos))
    refine Function.Surjective.pathConnectedSpace (f := fun p : Circle × ↥(Ioo (0 : ℝ) 1) =>
      (⟨(p.2.1 : ℂ) * p.1, by
        refine ⟨by rw [mem_ball_zero_iff, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg p.2.2.1.le, Circle.norm_coe, mul_one]; exact p.2.2.2, fun h => ?_⟩
        simp [p.2.2.1.ne'] at h⟩ : ↥B)) (fun w => ?_) (by fun_prop)
    refine ⟨(nrm w, ⟨‖w.1‖, norm_pos_iff.2 fun h => w.2.2 h, by simpa using w.2.1⟩),
      Subtype.ext ?_⟩
    have hw : (‖w.1‖ : ℂ) ≠ 0 := by simpa using fun h => w.2.2 h
    show (‖w.1‖ : ℂ) * ((‖w.1‖⁻¹ : ℝ) • w.1) = w.1
    simp [Complex.real_smul, hw]
  have hsplit : ∀ c : C(Circle, W), ∃ (a : C(Circle, Circle)),
      δ (closedCurveClass c) = GreatCircle.winding (closedCurveClass a) • k ∧
        ∀ z, ρ (ContinuousMap.inclusion hWV (c z)) = a z := fun c => by
    let a : C(Circle, Circle) := ρ.comp ((ContinuousMap.inclusion hWV).comp c)
    let w : C(Circle, ↥B) := ⟨fun z => ⟨(Φ.symm ⟨(c z).1, hWV (c z).2⟩).2.1,
      (Φ.symm ⟨(c z).1, hWV (c z).2⟩).2.2, fun h => (hW (Φ.symm ⟨(c z).1, hWV (c z).2⟩)).1
        (by rw [Φ.apply_symm_apply]; exact (c z).2) h⟩, by fun_prop⟩
    have hc : c = P.comp (a.prodMk w) := ContinuousMap.ext fun z => Subtype.ext (by
      show (c z).1 = (Φ (Φ.symm ⟨(c z).1, hWV (c z).2⟩)).1
      rw [Φ.apply_symm_apply])
    refine ⟨a, ?_, fun z => rfl⟩
    rw [hc, closedCurveClass_comp_prodMk, map_add]
    have h1 : δ.comp (singularHomologyMap 1 (P.comp ((ContinuousMap.id Circle).prodMk
        (ContinuousMap.const _ (w 1))))) = (zmultiplesHom (ZMod 2) k).comp GreatCircle.winding := by
      refine addMonoidHom_ext_circle ?_
      simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
        zmultiplesHom_apply]
      rw [closedCurveClass_eq_loopHomologyClass (ContinuousMap.id Circle),
        GreatCircle.winding_turn, one_zsmul, hk]
      refine congrArg δ (closedCurveClass_eq_of_homotopic ?_)
      exact (ContinuousMap.Homotopic.refl P).comp ((ContinuousMap.Homotopic.refl _).prodMk
        (homotopic_const_of_joined (PathConnectedSpace.joined _ _)))
    have e1 := DFunLike.congr_fun h1 (closedCurveClass a)
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      zmultiplesHom_apply] at e1
    have h2 : δ (closedCurveClass (P.comp ((ContinuousMap.const _ (a 1)).prodMk w))) = 0 := by
      let T : C(Circle, W) := P.comp ((ContinuousMap.const _ 1).prodMk circ)
      have hT : T = m := ContinuousMap.ext fun z => Subtype.ext (by
        obtain ⟨h, e⟩ := hm z
        exact e.symm)
      have h3 : δ.comp (singularHomologyMap 1 T) = 0 := addMonoidHom_ext_circle (by
        rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass, hT,
          ContinuousMap.comp_id, h0]
        rfl)
      have e3 := DFunLike.congr_fun h3 (closedCurveClass (nrm.comp w))
      rw [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass] at e3
      refine Eq.trans (congrArg δ (closedCurveClass_eq_of_homotopic ?_)) e3
      exact (ContinuousMap.Homotopic.refl P).comp (ContinuousMap.Homotopic.prodMk
        (homotopic_const_of_joined (PathConnectedSpace.joined _ _))
        (hretract.comp (ContinuousMap.Homotopic.refl w)))
    rw [h2, add_zero]
    exact e1
  refine ⟨β, ?_, fun β' hβ' => ?_⟩
  · refine addMonoidHom_ext_closedCurveClass fun c => ?_
    obtain ⟨a, ha, hρ⟩ := hsplit c
    rw [restrictHom_closedCurveClass, ha]
    simp only [β, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      zmultiplesHom_apply]
    rw [show ρ.comp ((ContinuousMap.inclusion hWV).comp c) = a from ContinuousMap.ext hρ]
  · refine addMonoidHom_ext_closedCurveClass fun c => ?_
    let a : C(Circle, Circle) := ρ.comp c
    let b : C(Circle, ↥(ball (0 : ℂ) 1)) := ⟨fun z => (Φ.symm (c z)).2, by fun_prop⟩
    let G : C(Circle × ↥(ball (0 : ℂ) 1), V) := ⟨Φ, Φ.continuous⟩
    have hc : c = G.comp (a.prodMk b) := ContinuousMap.ext fun z =>
      (Φ.apply_symm_apply (c z)).symm
    have hball := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, by simp⟩
    have hb : closedCurveClass (G.comp ((ContinuousMap.const _ (a 1)).prodMk b)) = 0 := by
      rw [show G.comp ((ContinuousMap.const _ (a 1)).prodMk b) =
        (G.comp ((ContinuousMap.const _ (a 1)).prodMk (ContinuousMap.id _))).comp b from rfl,
        ← singularHomologyMap_closedCurveClass, closedCurveClass_eq_zero, map_zero]
    have h1 : β'.comp (singularHomologyMap 1 (G.comp ((ContinuousMap.id Circle).prodMk
        (ContinuousMap.const _ (b 1))))) = (zmultiplesHom (ZMod 2) k).comp GreatCircle.winding := by
      refine addMonoidHom_ext_circle ?_
      simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
        zmultiplesHom_apply]
      rw [closedCurveClass_eq_loopHomologyClass (ContinuousMap.id Circle),
        GreatCircle.winding_turn, one_zsmul, hk, ← hβ', restrictHom_closedCurveClass]
      refine congrArg β' (closedCurveClass_eq_of_homotopic ?_)
      exact (ContinuousMap.Homotopic.refl G).comp ((ContinuousMap.Homotopic.refl _).prodMk
        (homotopic_const_of_joined (Z := ↥(ball (0 : ℂ) 1))
          (b := ⟨(r : ℂ) * (1 : Circle), (hrz 1).1⟩)
          (PathConnectedSpace.joined _ _)))
    have e1 := DFunLike.congr_fun h1 (closedCurveClass a)
    simp only [AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      zmultiplesHom_apply] at e1
    simp only [β, AddMonoidHom.comp_apply, singularHomologyMap_closedCurveClass,
      zmultiplesHom_apply]
    rw [show ρ.comp c = a from rfl, hc, closedCurveClass_comp_prodMk, map_add, hb, map_zero,
      add_zero]
    exact e1

end Canon

end
