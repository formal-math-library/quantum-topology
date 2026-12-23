/-
The relations of the sides of the regions in the fundamental group.
-/
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Orientation
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Pieces
import Mathlib.Analysis.Convex.Contractible

/-!
# The relations of pairs of pants in the fundamental group

A path transport has potentials over the planes of the bands and over the halves of the charts.
The quotient at an end of the two potentials there is constant up to the loops of the chart, so
that the sides of the regions get elements with the relations of pairs of pants which generate.

## Main results

* `NormalSurfaces.Conjugacy.Pants.endVal_conj`, `quotient_mem_coset`: the potentials at an end.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.Conjugacy

section Transport

open PathTransport

variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G] (τ : PathTransport X G)

/-- A potential along an embedding gives one on the image. -/
theorem isPotentialOn_image {Y : Type} [TopologicalSpace Y] [Nonempty Y] {f : C(Y, X)}
    (hf : IsEmbedding f) {S : Set Y} {v : Y → G} (h : (τ.comap f).IsPotentialOn S v) (c : G) :
    τ.IsPotentialOn (f '' S) fun x => c * v (invFun f x) := by
  intro a b γ hγ
  choose l hlS hl using hγ
  have hl0 : f (l 0) = a := (hl 0).trans γ.source
  have hl1 : f (l 1) = b := (hl 1).trans γ.target
  let p : Path (l 0) (l 1) :=
    { toFun := l
      continuous_toFun := hf.continuous_iff.2 (by
        rw [show f ∘ l = γ from funext hl]
        exact γ.continuous)
      source' := rfl
      target' := rfl }
  have hp : τ.toFun γ = (v (l 0))⁻¹ * v (l 1) :=
    (τ.toFun_congr γ (p.map f.continuous) fun t => (hl t).symm).trans (h p hlS)
  rw [hp, ← hl0, ← hl1]
  simp only [leftInverse_invFun hf.injective _]
  group

/-- A band has a potential over its plane, which a period multiplies by one element. -/
theorem exists_band_potential {b : ℝ × ℝ → X} (hb : Continuous b)
    (hper : ∀ q : ℝ × ℝ, b (q.1 + 1, q.2) = b q) :
    ∃ (u : ℝ × ℝ → G) (c : G),
      (∀ {q q' : ℝ × ℝ} (γ : Path q q'), τ.toFun (γ.map hb) = (u q)⁻¹ * u q') ∧
      ∀ (q : ℝ × ℝ) (n : ℤ), u (q + ((n : ℝ), 0)) = c ^ n * u q := by
  obtain ⟨u, hu⟩ := (τ.comap ⟨b, hb⟩).exists_eq_trivial_gauge
  have hγ : ∀ {q q' : ℝ × ℝ} (γ : Path q q'), τ.toFun (γ.map hb) = (u q)⁻¹ * u q' :=
    fun {q q'} γ =>
      (congrArg (fun ρ : PathTransport (ℝ × ℝ) G => ρ.toFun γ) hu).trans (trivial_gauge_toFun u γ)
  have hone : ∀ q : ℝ × ℝ, u (q + (1, 0)) = u (1, 0) * (u (0, 0))⁻¹ * u q := fun q => by
    have e := τ.toFun_congr ((Path.segment ((1 : ℝ), (0 : ℝ)) (q + (1, 0))).map hb)
      ((Path.segment ((0 : ℝ), (0 : ℝ)) q).map hb) fun t => by
        show b _ = b _
        rw [← hper (Path.segment ((0 : ℝ), (0 : ℝ)) q t)]
        refine congrArg b ?_
        ext <;> simp [AffineMap.lineMap_apply_module]
        ring
    rw [hγ, hγ] at e
    rw [mul_assoc, ← e]
    group
  refine ⟨u, u (1, 0) * (u (0, 0))⁻¹, fun γ => hγ γ, fun q n => ?_⟩
  induction n using Int.induction_on with
  | zero => simp [Prod.mk_zero_zero]
  | succ k ih =>
    rw [show q + (((k + 1 : ℤ) : ℝ), 0) = q + (((k : ℤ) : ℝ), 0) + (1, 0) by
      ext <;> simp
      ring, hone, ih, add_comm (k : ℤ) 1, zpow_one_add]
    group
  | pred k ih =>
    have e := hone (q + (((-(k : ℤ) - 1 : ℤ) : ℝ), 0))
    rw [show q + (((-(k : ℤ) - 1 : ℤ) : ℝ), 0) + (1, 0) = q + (((-(k : ℤ) : ℤ) : ℝ), 0) by
      ext <;> simp
      ring, ih] at e
    rw [eq_comm, ← eq_inv_mul_iff_mul_eq] at e
    rw [e, show -(k : ℤ) - 1 = -1 + -(k : ℤ) by ring, zpow_add, zpow_neg_one]
    group

end Transport

namespace Pants

open Canon Canon.PantsChart

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}

/-- The radius of height one at the ends of a chart. -/
theorem radius_one_mem (C : PantsChart P b) :
    0 < C.width * ((√(1 + (1 : ℝ) ^ 2))⁻¹ * 1) ∧ C.width * ((√(1 + (1 : ℝ) ^ 2))⁻¹ * 1) < 1 :=
  ⟨(C.radius_mem one_pos).1,
    (C.radius_mem one_pos).2.trans_le (C.width_le.trans (by norm_num))⟩

/-- The point of height one at an end, where the angle is zero. -/
def endBase (C : PantsChart P b) (l : Fin 3) : PuncturedPlane :=
  PuncturedPlane.endPt l (radius_one_mem C) 0

theorem endBase_mem (C : PantsChart P b) (l : Fin 3) : endBase C l ∈ PuncturedPlane.half true := by
  refine PuncturedPlane.mem_half_of_nonneg ?_
  have := (radius_one_mem C).1
  rcases (by fin_cases l <;> simp : l = 0 ∨ l = 1 ∨ l = 2) with rfl | rfl | rfl <;>
    simp only [endBase, PuncturedPlane.endPt, PuncturedPlane.halfSign, cond_true, one_mul,
      Complex.slitEnd, Matrix.cons_val]
  · simp [-Complex.ofReal_mul]
  · simp [-Complex.ofReal_mul]
  · rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im,
      show 2 * Real.pi * ((0 : ℝ) + 1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    positivity

variable {G : Type*} [Group G] {τ : PathTransport F G} {u : ℝ × ℝ → G}

/-- The quotient of the potentials at height one of an end. -/
def endVal (C : PantsChart P b) (l : Fin 3) (v : Bool → PuncturedPlane → G) (u : ℝ × ℝ → G) : G :=
  v true (endBase C l) * (u (0, C.sign l))⁻¹

variable (hbc : ∀ i, Continuous (b i)) (C : PantsChart P b) {v : Bool → PuncturedPlane → G}
  (hv : ∀ ε, (τ.comap (chartMap C)).IsPotentialOn (PuncturedPlane.half ε) (v ε))
  (h0 : ∀ ε, v ε PuncturedPlane.origin = 1) {i : Fin P.numComponents} (l : Fin 3)
  (hi : (C.side l).1 = i)
  (hu : ∀ {q q' : ℝ × ℝ} (γ : Path q q'), τ.toFun (γ.map (hbc i)) = (u q)⁻¹ * u q')

include hv h0 hi hu in
/-- The circle of height one about an end, in the potentials: a power of the period. -/
theorem endVal_conj {c : G} (hper : ∀ (q : ℝ × ℝ) (n : ℤ), u (q + ((n : ℝ), 0)) = c ^ n * u q) :
    endVal C l v u * c ^ endTurn (C.turn l) * (endVal C l v u)⁻¹ =
      ![PuncturedPlane.gap v (PuncturedPlane.realPt (-2) (by norm_num)),
        (PuncturedPlane.gap v (PuncturedPlane.realPt 2 (by norm_num)))⁻¹,
        PuncturedPlane.gap v (PuncturedPlane.realPt (-2) (by norm_num)) *
          (PuncturedPlane.gap v (PuncturedPlane.realPt 2 (by norm_num)))⁻¹] l := by
  rw [← PuncturedPlane.end_eq hv h0 l (radius_one_mem C)
    (A := fun a => u (C.turn l * a, C.sign l)) fun s t => ?_]
  · have h1 : u (C.turn l * 1, C.sign l) =
        c ^ endTurn (C.turn l) * u (C.turn l * 0, C.sign l) := by
      rw [← hper]
      refine congrArg u (Prod.ext ?_ ?_) <;> simp [endTurn_cast (C.turn_eq l)]
    simp only [h1, endVal, endBase, mul_zero]
    group
  · let g : ℝ → ℝ × ℝ := fun a => (C.turn l * a, C.sign l)
    have hg : Continuous g := by fun_prop
    refine Eq.trans ?_ (hu ((Path.segment s t).map hg))
    refine τ.toFun_congr _ _ fun a => ?_
    show C.toFun (Complex.slitEnd l (C.width * ((√(1 + (1 : ℝ) ^ 2))⁻¹ * 1))
      (Path.segment s t a)) = b i (g (Path.segment s t a))
    rw [C.apply_end l _ 1 one_pos, hi, mul_one]
    rfl

variable {S : Subgroup G} (hS : ∀ z, z ∈ PuncturedPlane.half true → z ∈ PuncturedPlane.half false →
  PuncturedPlane.gap v z ∈ S)

omit [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] in
include hS in
/-- Where both halves meet, the potentials differ by the subgroup of the gaps. -/
theorem mul_inv_mem_of_gap {z : PuncturedPlane} {ε ε' : Bool} (h : z ∈ PuncturedPlane.half ε)
    (h' : z ∈ PuncturedPlane.half ε') : v ε z * (v ε' z)⁻¹ ∈ S := by
  cases ε <;> cases ε'
  · simp
  · simpa [PuncturedPlane.gap] using S.inv_mem (hS _ h' h)
  · exact hS _ h h'
  · simp

include hv hi hu hS in
/-- Along an end the quotient of the potentials stays in one coset. -/
theorem quotient_mem_coset {q : ℝ × ℝ} (hq : 0 < C.sign l * q.2) {z : PuncturedPlane}
    (hz : (chartMap C) z = b i q) {ε : Bool} (hε : z ∈ PuncturedPlane.half ε) :
    v ε z * (u q)⁻¹ * (endVal C l v u)⁻¹ ∈ S := by
  classical
  set sg := C.sign l
  set D : Set (ℝ × ℝ) := {q | 0 < sg * q.2}
  have hDo : IsOpen D := isOpen_lt continuous_const (by fun_prop)
  have hDc : Convex ℝ D := fun x hx y hy a c ha hc hac => by
    show 0 < sg * (a • x + c • y).2
    simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]
    rcases ha.lt_or_eq with h | rfl
    · nlinarith [mul_pos h (show 0 < sg * x.2 from hx),
        mul_nonneg hc (show (0 : ℝ) ≤ sg * y.2 from (show 0 < sg * y.2 from hy).le)]
    · obtain rfl : c = 1 := by linarith
      simpa using (show 0 < sg * y.2 from hy)
  have : PreconnectedSpace D := Subtype.preconnectedSpace hDc.isPreconnected
  have habs : ∀ w : D, 0 < |w.1.2| := fun w => abs_pos.2 fun h => by
    have hw : 0 < sg * w.1.2 := w.2
    rw [h, mul_zero] at hw
    exact lt_irrefl _ hw
  let Z : D → PuncturedPlane := fun w =>
    ⟨Complex.slitEnd l (C.width * ((√(1 + |w.1.2| ^ 2))⁻¹ * |w.1.2|)) (C.turn l * w.1.1),
      C.end_mem (habs w) _ l⟩
  have hZb : ∀ w : D, (chartMap C) (Z w) = b i w.1 := fun w => (C.band_eq hi w.2 w.1.1).symm
  have hZc : Continuous Z := (isOpenEmbedding_chartMap C).isEmbedding.continuous_iff.2 (by
    rw [show (chartMap C) ∘ Z = fun w : D => b i w.1 from funext hZb]
    exact (hbc i).comp continuous_subtype_val)
  obtain rfl : z = Z ⟨q, hq⟩ := (injective_chartMap C) (hz.trans (hZb ⟨q, hq⟩).symm)
  let val : Bool → D → G := fun ε w => v ε (Z w) * (u w.1)⁻¹ * (endVal C l v u)⁻¹
  have hmove : ∀ (ε' ε : Bool) (w : D), Z w ∈ PuncturedPlane.half ε → Z w ∈ PuncturedPlane.half ε' →
      val ε w ∈ S → val ε' w ∈ S := fun ε' ε w h h' hval => by
    have hgap := mul_inv_mem_of_gap hS h' h
    have := S.mul_mem hgap hval
    convert this using 1
    simp only [val]
    group
  have hcov : ∀ w : D, ∃ ε, Z w ∈ PuncturedPlane.half ε := fun w => by
    rcases le_total 0 (Z w).1.im with h | h
    · exact ⟨true, PuncturedPlane.mem_half_of_nonneg (by simpa [PuncturedPlane.halfSign] using h)⟩
    · exact ⟨false, PuncturedPlane.mem_half_of_nonneg (by simpa [PuncturedPlane.halfSign] using h)⟩
  let f : D → Prop := fun w => ∀ ε, Z w ∈ PuncturedPlane.half ε → val ε w ∈ S
  have hloc : IsLocallyConstant f := (IsLocallyConstant.iff_eventually_eq f).2 fun w => by
    obtain ⟨ε₀, h₀⟩ := hcov w
    set O := Z ⁻¹' PuncturedPlane.half ε₀
    have hO : IsOpen (Subtype.val '' O) :=
      hDo.isOpenMap_subtype_val _ ((PuncturedPlane.isOpen_half ε₀).preimage hZc)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hO w.1 ⟨w, h₀, rfl⟩
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds w.1 hδ)] with w' hw'
    have hseg : ∀ t, Path.segment w.1 w'.1 t ∈ Subtype.val '' O := fun t => hball <| by
      refine (convex_ball w.1 δ).segment_subset (Metric.mem_ball_self hδ) hw' ?_
      rw [← Path.range_segment]
      exact ⟨t, rfl⟩
    choose L hLO hL using hseg
    have h0' : L 0 = w := Subtype.ext ((hL 0).trans (Path.segment w.1 w'.1).source)
    have h1' : L 1 = w' := Subtype.ext ((hL 1).trans (Path.segment w.1 w'.1).target)
    let p : Path w w' :=
      { toFun := L
        continuous_toFun := IsEmbedding.subtypeVal.continuous_iff.2 (by
          rw [show Subtype.val ∘ L = Path.segment w.1 w'.1 from funext hL]
          exact (Path.segment w.1 w'.1).continuous)
        source' := h0'
        target' := h1' }
    have e := (hv ε₀ (p.map hZc) hLO).symm.trans
      ((τ.toFun_congr ((p.map hZc).map (chartMap C).continuous)
        ((Path.segment w.1 w'.1).map (hbc i))
          fun t => (hZb (L t)).trans (congrArg (b i) (hL t))).trans
          (hu _))
    have hconst : val ε₀ w' = val ε₀ w := by
      have e' : v ε₀ (Z w') = v ε₀ (Z w) * ((u w.1)⁻¹ * u w'.1) := by rw [← e]; group
      simp only [val, e']
      group
    have h' : Z w' ∈ PuncturedPlane.half ε₀ := h1' ▸ hLO 1
    refine propext ⟨fun hf ε hε => hmove ε ε₀ w h₀ hε (hconst ▸ hf ε₀ h'),
      fun hf ε hε => hmove ε ε₀ w' h' hε (hconst.symm ▸ hf ε₀ h₀)⟩
  let q₀ : D := ⟨(0, sg), by rcases C.sign_eq l with h | h <;> simp [D, sg, h]⟩
  have hbase : f q₀ := fun ε hε => by
    have hZ₀ : Z q₀ = endBase C l := by
      refine Subtype.ext ?_
      rcases C.sign_eq l with h | h <;>
        simp [Z, q₀, endBase, PuncturedPlane.endPt, sg, h]
    refine hmove ε true q₀ (hZ₀ ▸ endBase_mem C l) hε ?_
    simp only [val, hZ₀, endVal, q₀, sg]
    rw [mul_inv_cancel]
    exact S.one_mem
  exact (hloc.apply_eq_of_preconnectedSpace q₀ ⟨q, hq⟩).mp hbase ε hε

end Pants

end NormalSurfaces.Conjugacy
