import Canon.Skein.CharacterVariety.Scheme
import Canon.Skein.CharacterVariety.Scheme.Sanity

open scoped MatrixGroups

namespace Skein

namespace LoopTracePathIndependence

variable {M : Type*} [TopologicalSpace M]

theorem trans_symm_trans {a b d : M} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient a d) :
    Path.Homotopic.Quotient.trans γ
      (Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm γ) δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

theorem symm_trans_trans {a b d : M} (γ : Path.Homotopic.Quotient a b)
    (δ : Path.Homotopic.Quotient b d) :
    Path.Homotopic.Quotient.trans (Path.Homotopic.Quotient.symm γ)
      (Path.Homotopic.Quotient.trans γ δ) = δ := by
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.refl_trans]

theorem mk_conj_eq {b y : M} (c : Path y y) (p q : Path b y) :
    FundamentalGroup.Concat.mk ((q.trans c).trans q.symm) =
      FundamentalGroup.Concat.mk (q.trans p.symm) *
        FundamentalGroup.Concat.mk ((p.trans c).trans p.symm) *
          (FundamentalGroup.Concat.mk (q.trans p.symm))⁻¹ := by
  rw [FundamentalGroup.Concat.inv_mk, FundamentalGroup.Concat.mk_mul_mk,
    FundamentalGroup.Concat.mk_mul_mk]
  unfold FundamentalGroup.Concat.mk
  congr 2
  simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc, symm_trans_trans]

end LoopTracePathIndependence

section Loops

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M]

theorem sl2CharacterVariety.loopTrace_eq_trace_conj {y : M} (c : Path y y)
    (p : Path (PathConnectedSpace.nonempty (X := M)).some y)
    (x : sl2CharacterVarietyOfSpace M) :
    sl2CharacterVariety.loopTrace c x =
      sl2CharacterVariety.trace (FundamentalGroup.Concat.mk ((p.trans c).trans p.symm)) x := by
  rw [sl2CharacterVariety.loopTrace, LoopTracePathIndependence.mk_conj_eq c p, trace_conj]

theorem sl2CharacterVariety.loopTrace_congr_homotopic {y : M} {c₁ c₂ : Path y y}
    (h : c₁.Homotopic c₂) :
    sl2CharacterVariety.loopTrace c₁ = sl2CharacterVariety.loopTrace c₂ := by
  funext x
  set p := PathConnectedSpace.somePath (PathConnectedSpace.nonempty (X := M)).some y
  rw [sl2CharacterVariety.loopTrace_eq_trace_conj c₁ p,
    sl2CharacterVariety.loopTrace_eq_trace_conj c₂ p]
  congr 1
  exact congrArg (fun z => MulOpposite.op (FundamentalGroup.fromPath z))
    (Quotient.sound (((Path.Homotopic.refl p).hcomp h).hcomp (Path.Homotopic.refl p.symm)))

theorem sl2CharacterVariety.loopTrace_conj_path {y z : M} (c : Path y y) (r : Path y z) :
    sl2CharacterVariety.loopTrace ((r.symm.trans c).trans r) =
      sl2CharacterVariety.loopTrace c := by
  funext x
  set p := PathConnectedSpace.somePath (PathConnectedSpace.nonempty (X := M)).some y
  rw [sl2CharacterVariety.loopTrace_eq_trace_conj _ (p.trans r),
    sl2CharacterVariety.loopTrace_eq_trace_conj c p]
  congr 1
  unfold FundamentalGroup.Concat.mk
  congr 2
  simp only [Path.trans_symm, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.trans_assoc,
    LoopTracePathIndependence.trans_symm_trans]

theorem sl2CharacterVariety.loopTrace_symm_eq_trace_conj {y : M} (c : Path y y)
    (p : Path (PathConnectedSpace.nonempty (X := M)).some y)
    (x : sl2CharacterVarietyOfSpace M) :
    sl2CharacterVariety.loopTrace c.symm x =
      sl2CharacterVariety.trace (FundamentalGroup.Concat.mk ((p.trans c).trans p.symm)) x := by
  rw [sl2CharacterVariety.loopTrace_symm, sl2CharacterVariety.loopTrace_eq_trace_conj c p]

end Loops

theorem slopeCurve_injective_of_isCoprime (g : Circle → Circle) {p q : ℤ}
    (hpq : IsCoprime p q) :
    Function.Injective (fun v : Circle => (v ^ q, v ^ p * g (v ^ q))) := by
  intro v w h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [h1] at h2
  have h2' : v ^ p = w ^ p := mul_right_cancel h2
  obtain ⟨a, b, hab⟩ := hpq
  calc v = v ^ (a * p + b * q) := by rw [hab, zpow_one]
    _ = (v ^ p) ^ a * (v ^ q) ^ b := by rw [zpow_add, zpow_mul', zpow_mul']
    _ = (w ^ p) ^ a * (w ^ q) ^ b := by rw [h2', h1]
    _ = w ^ (a * p + b * q) := by rw [zpow_add, zpow_mul', zpow_mul']
    _ = w := by rw [hab, zpow_one]

theorem slopeCurve_not_injective_two_zero (g : Circle → Circle) :
    ¬ Function.Injective (fun v : Circle => (v ^ (0 : ℤ), v ^ (2 : ℤ) * g (v ^ (0 : ℤ)))) := by
  intro h
  have h2 : Circle.exp Real.pi ^ (2 : ℤ) = 1 := by
    rw [zpow_two, ← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
  have hne : Circle.exp Real.pi ≠ 1 := by
    intro h1
    have h1' := congrArg (fun z : Circle => (z : ℂ)) h1
    simp only [Circle.coe_exp, Complex.exp_pi_mul_I, Circle.coe_one] at h1'
    norm_num at h1'
  exact hne (h (a₁ := Circle.exp Real.pi) (a₂ := 1) (by simp only [zpow_zero, h2, one_zpow]))

end Skein

local notation "𝕊³" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

namespace KnotTube

variable {f : Circle → 𝕊³} (T : KnotTube f)

theorem torus_injective : Function.Injective T.torus := fun x y hxy => by
  have h := T.isEmbedding.injective
    (a₁ := (x.1, ⟨x.2, by
      simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩))
    (a₂ := (y.1, ⟨y.2, by
      simp only [Metric.mem_closedBall, dist_zero_right, Circle.norm_coe, le_refl]⟩))
    (congrArg Subtype.val hxy)
  exact Prod.ext (Prod.mk.inj h).1 (Circle.ext
    (congrArg (fun z : Metric.closedBall (0 : ℂ) 1 => (z : ℂ)) (Prod.mk.inj h).2))

theorem slopeCurve_injective (g : C(Circle, Circle)) {p q : ℤ} (hpq : IsCoprime p q) :
    Function.Injective (fun v : Circle => T.torus (v ^ q, v ^ p * g (v ^ q))) :=
  (T.torus_injective).comp (Skein.slopeCurve_injective_of_isCoprime g hpq)

end KnotTube
