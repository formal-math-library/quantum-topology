import Canon.Other.Proofs.Subfactor.FiniteVonNeumann
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Module.Constructions
import Mathlib.Analysis.VonNeumannAlgebra.Basic

/-!
# Finite von Neumann algebras from tracial vectors

A von Neumann algebra on a Hilbert space with a unit vector `ξ` that is tracial and cyclic for the
commutant is a finite von Neumann algebra in the space-free sense, with trace `a ↦ ⟪ξ, a ξ⟫`.
-/

open scoped InnerProductSpace ComplexOrder
open Filter Topology

universe u

namespace Canon.VonNeumannAlgebra

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

instance isClosed (S : VonNeumannAlgebra H) : IsClosed (S.toStarSubalgebra : Set (H →L[ℂ] H)) := by
  rw [_root_.VonNeumannAlgebra.coe_toStarSubalgebra, ← S.centralizer_centralizer]
  exact Set.isClosed_centralizer _

end Canon.VonNeumannAlgebra

namespace Canon

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A separating tracial vector of a von Neumann algebra: a unit vector whose vector functional
is a trace, separating for the algebra in the equivalent form of being cyclic for its commutant.

-/
structure IsSeparatingTracialVector (S : VonNeumannAlgebra H) (ξ : H) : Prop where
  /-- The vector has norm one. -/
  norm_eq_one : ‖ξ‖ = 1
  /-- The vector functional is tracial. -/
  inner_mul_comm : ∀ a ∈ S, ∀ b ∈ S, ⟪ξ, (a * b) ξ⟫_ℂ = ⟪ξ, (b * a) ξ⟫_ℂ
  /-- The vector is cyclic for the commutant. -/
  cyclic_commutant :
    (Submodule.span ℂ
      ((fun y : H →L[ℂ] H => y ξ) '' (S.commutant : Set (H →L[ℂ] H)))).topologicalClosure
      = ⊤

namespace IsSeparatingTracialVector

variable {S : VonNeumannAlgebra H} {ξ : H}

theorem ext (hξ : IsSeparatingTracialVector S ξ) {a b : H →L[ℂ] H} (ha : a ∈ S) (hb : b ∈ S)
    (h : a ξ = b ξ) : a = b := by
  refine ContinuousLinearMap.ext_on (Submodule.dense_iff_topologicalClosure_eq_top.2
    hξ.cyclic_commutant) ?_
  rintro _ ⟨y, hy, rfl⟩
  have key : ∀ {c}, c ∈ S → c (y ξ) = y (c ξ) := fun hc =>
    congrArg (fun T : H →L[ℂ] H => T ξ) (VonNeumannAlgebra.mem_commutant_iff.1 hy _ hc)
  simp only [key ha, key hb, h]

theorem exists_strong_limit (hξ : IsSeparatingTracialVector S ξ) {x : ℕ → H →L[ℂ] H}
    (hx : ∀ n, x n ∈ S) (hnorm : ∀ n, ‖x n‖ ≤ 1) (hc : CauchySeq fun n => x n ξ) :
    ∃ a ∈ S, ‖a‖ ≤ 1 ∧ ∀ v, Tendsto (fun n => x n v) atTop (𝓝 (a v)) := by
  let V : Submodule ℂ H :=
    { carrier := {v | CauchySeq fun n => x n v}
      add_mem' := fun {u v} hu hv => by simpa using! hu.add hv
      zero_mem' := by simpa using! (cauchySeq_const (0 : H) (β := ℕ))
      smul_mem' := fun c v hv => by simpa [Function.comp_def] using!
        (uniformContinuous_const_smul c).comp_cauchySeq hv }
  have hclosed : IsClosed (V : Set H) := by
    refine isClosed_iff_frequently.2 fun v hv => ?_
    show CauchySeq fun n => x n v
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨w, hw, hwv⟩ :=
      (hv.and_eventually (Metric.ball_mem_nhds v (by positivity : 0 < ε / 3))).exists
    obtain ⟨K, hK⟩ := Metric.cauchySeq_iff.1 hw (ε / 3) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    have hb : ∀ k, dist (x k v) (x k w) ≤ dist v w := fun k => by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      simpa using (x k).le_of_opNorm_le (hnorm k) (v - w)
    have hwv' : dist v w < ε / 3 := by rwa [dist_comm]
    linarith [hK m hm n hn, hb m, hb n, dist_triangle4_right (x m v) (x n v) (x m w) (x n w)]
  have hV : V = ⊤ := by
    rw [eq_top_iff, ← hξ.cyclic_commutant]
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) hclosed
    rintro _ ⟨y, hy, rfl⟩
    show CauchySeq fun n => x n (y ξ)
    have key : ∀ n, x n (y ξ) = y (x n ξ) := fun n =>
      congrArg (fun T : H →L[ℂ] H => T ξ) (VonNeumannAlgebra.mem_commutant_iff.1 hy _ (hx n))
    simpa only [key] using! y.uniformContinuous.comp_cauchySeq hc
  choose f hf using fun v : H => cauchySeq_tendsto_of_complete
    (show v ∈ V from hV ▸ Submodule.mem_top)
  let l : H →ₗ[ℂ] H :=
    { toFun := f
      map_add' := fun u v => tendsto_nhds_unique (hf (u + v)) (by simpa using (hf u).add (hf v))
      map_smul' := fun c v =>
        tendsto_nhds_unique (hf (c • v)) (by simpa using (hf v).const_smul c) }
  have hl : ∀ v, ‖l v‖ ≤ 1 * ‖v‖ := fun v =>
    le_of_tendsto' (hf v).norm fun n => (x n).le_of_opNorm_le (hnorm n) v
  refine ⟨l.mkContinuous 1 hl, ?_, l.mkContinuous_norm_le zero_le_one hl, hf⟩
  rw [← S.commutant_commutant]
  refine VonNeumannAlgebra.mem_commutant_iff.2 fun y hy => ContinuousLinearMap.ext fun v => ?_
  have key : ∀ n, y (x n v) = x n (y v) := fun n =>
    (congrArg (fun T : H →L[ℂ] H => T v)
      (VonNeumannAlgebra.mem_commutant_iff.1 hy _ (hx n))).symm
  exact tendsto_nhds_unique (((y.continuous.tendsto _).comp (hf v)).congr key) (hf (y v))

theorem inner_star_mul_self (a : H →L[ℂ] H) (v : H) :
    ⟪v, (star a * a) v⟫_ℂ = ((‖a v‖ ^ 2 : ℝ) : ℂ) := by
  rw [ContinuousLinearMap.star_eq_adjoint]
  show ⟪v, ContinuousLinearMap.adjoint a (a v)⟫_ℂ = _
  rw [ContinuousLinearMap.adjoint_inner_right, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem exists_limit (hξ : IsSeparatingTracialVector S ξ) {x : ℕ → H →L[ℂ] H} (hx : ∀ n, x n ∈ S)
    (hnorm : ∀ n, ‖x n‖ ≤ 1)
    (hc : ∀ ε > (0 : ℝ), ∃ K, ∀ m ≥ K, ∀ n ≥ K,
      (⟪ξ, (star (x m - x n) * (x m - x n)) ξ⟫_ℂ).re < ε) :
    ∃ a ∈ S, ‖a‖ ≤ 1 ∧
      Tendsto (fun n => (⟪ξ, (star (x n - a) * (x n - a)) ξ⟫_ℂ).re) atTop (𝓝 0) := by
  have key : ∀ a : H →L[ℂ] H, (⟪ξ, (star a * a) ξ⟫_ℂ).re = ‖a ξ‖ ^ 2 :=
    fun a => by rw [inner_star_mul_self, Complex.ofReal_re]
  simp only [key, sub_apply] at hc ⊢
  have hcauchy : CauchySeq fun n => x n ξ := by
    refine Metric.cauchySeq_iff.2 fun ε hε => ?_
    obtain ⟨K, hK⟩ := hc (ε ^ 2) (by positivity)
    refine ⟨K, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le (hK m hm n hn)
  obtain ⟨a, ha, ha1, hlim⟩ := hξ.exists_strong_limit hx hnorm hcauchy
  exact ⟨a, ha, ha1, by simpa using ((tendsto_sub_nhds_zero_iff.2 (hlim ξ)).norm.pow 2)⟩

/-- The finite von Neumann algebra given by a tracial vector, with trace `a ↦ ⟪ξ, a ξ⟫`. -/
@[reducible] noncomputable def finiteVonNeumannAlgebra (hξ : IsSeparatingTracialVector S ξ) :
    FiniteVonNeumannAlgebra S.toStarSubalgebra where
  tr :=
    { toFun := fun a => ⟪ξ, (a : H →L[ℂ] H) ξ⟫_ℂ
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp }
  tr_mul_comm a b := hξ.inner_mul_comm _ a.2 _ b.2
  tr_one := by simp [hξ.norm_eq_one]
  tr_star_mul_self_pos a ha := by
    have hne : (a : H →L[ℂ] H) ξ ≠ 0 := fun h =>
      ha (Subtype.ext (hξ.ext a.2 (zero_mem S) (by simpa using! h)))
    show 0 < ⟪ξ, (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) ξ⟫_ℂ
    rw [inner_star_mul_self]
    exact_mod_cast pow_pos (norm_pos_iff.2 hne) 2
  complete_unitBall x hx hc := by
    obtain ⟨a, ha, ha1, hlim⟩ := hξ.exists_limit (x := fun n => (x n : H →L[ℂ] H))
      (fun n => (x n).2) hx hc
    exact ⟨⟨a, ha⟩, ha1, hlim⟩

end IsSeparatingTracialVector

end Canon
