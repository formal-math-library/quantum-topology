/-
Tests of the notions of `Canon.Skein.Link.Basic`: links and framed knots, curves in a thickened
surface, the trivial knot, the signed product of traces, and boundary framed links.
-/
import Canon.Skein.Link.Basic
import Canon.CharacterVariety.Character
import Canon.Lemmas.Skein.ThickenedCylinderLinks
import Canon.Lemmas.Skein.LevelChange
import Canon.Lemmas.Skein.StripBoxes
import Canon.Lemmas.Skein.StripSkewBoxes
import Canon.Lemmas.TopManifold.Boundary
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Order.IntermediateValue

noncomputable section

namespace FramedLink

open Set unitInterval

variable {M : Type*} [TopologicalSpace M]

theorem isKnot_iff_isConnected_iUnion_image [T2Space M] (L : FramedLink M)
    {S : Set (Circle × I × I)} (hS : IsConnected S) :
    L.IsKnot ↔ IsConnected (⋃ k, L.toFun k '' S) := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Fintype.card_eq_one_iff.1 h
    have hU : (⋃ j, L.toFun j '' S) = L.toFun k '' S := by
      ext x
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j, hj⟩
        rwa [hk j] at hj
      · exact fun hx => ⟨k, hx⟩
    rw [hU]
    exact hS.image _ (L.toFun k).continuous.continuousOn
  · intro h
    obtain ⟨x, hx⟩ := h.nonempty
    obtain ⟨k, -⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp⟩ := hS.nonempty
    refine Fintype.card_eq_one_iff.2 ⟨k, fun j => ?_⟩
    by_contra hjk
    have hc : ∀ i, IsClosed (range (L.toFun i)) := fun i =>
      (isCompact_range (L.toFun i).continuous).isClosed
    have hdis : ∀ i, i ≠ k → ∀ a b, L.toFun k a ≠ L.toFun i b := by
      intro i hi a b hab
      exact hi (congrArg Prod.fst (@L.injective (k, a) (i, b) hab)).symm
    obtain ⟨y, -, hyk, hyo⟩ := isPreconnected_closed_iff.1 h.isPreconnected
      (range (L.toFun k)) (⋃ i, ⋃ (_ : i ≠ k), range (L.toFun i)) (hc k)
      (isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => hc i)
      (by
        intro z hz
        obtain ⟨i, hi⟩ := mem_iUnion.1 hz
        obtain ⟨a, -, rfl⟩ := hi
        by_cases hik : i = k
        · subst hik
          exact Or.inl ⟨a, rfl⟩
        · exact Or.inr (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨hik, ⟨a, rfl⟩⟩⟩))
      ⟨L.toFun k p, mem_iUnion.2 ⟨k, ⟨p, hp, rfl⟩⟩, ⟨p, rfl⟩⟩
      ⟨L.toFun j p, mem_iUnion.2 ⟨j, ⟨p, hp, rfl⟩⟩,
        mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hjk, ⟨p, rfl⟩⟩⟩⟩
    obtain ⟨a, rfl⟩ := hyk
    obtain ⟨i, hi⟩ := mem_iUnion.1 hyo
    obtain ⟨hik, b, hb⟩ := mem_iUnion.1 hi
    exact hdis i hik a b hb.symm

theorem isKnot_iff_isConnected_ribbon [T2Space M] (L : FramedLink M) :
    L.IsKnot ↔ IsConnected L.ribbon := by
  have hb : Continuous band :=
    Continuous.subtype_mk (by fun_prop : Continuous fun s : I => (1 + 2 * (s : ℝ)) / 4) _
  have hS : IsConnected (range fun q : Circle × I =>
      (q.1, band q.2, (⟨1 / 2, by norm_num, by norm_num⟩ : I))) :=
    isConnected_range (by fun_prop)
  have hR : L.ribbon = ⋃ k, L.toFun k '' range fun q : Circle × I =>
      (q.1, band q.2, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
    ext x
    simp only [ribbon, mem_ofPred_eq, mem_iUnion, ← range_comp, mem_range, Function.comp_apply,
      Prod.exists]
  rw [hR]
  exact L.isKnot_iff_isConnected_iUnion_image hS

theorem isKnot_iff_isConnected_iUnion_range [T2Space M] (L : FramedLink M) :
    L.IsKnot ↔ IsConnected (⋃ k, range (L.toFun k)) := by
  simp only [← image_univ]
  exact L.isKnot_iff_isConnected_iUnion_image isConnected_univ

theorem isConnected_iUnion_range_iff_card_eq_one [T2Space M] (L : FramedLink M) :
    IsConnected (⋃ k, range (L.toFun k)) ↔ Fintype.card L.ι = 1 :=
  L.isKnot_iff_isConnected_iUnion_range.symm

theorem isKnot_iff_isConnected_coreSet [T2Space M] (L : FramedLink M) :
    L.IsKnot ↔ IsConnected L.coreSet := by
  have hS : IsConnected (range fun θ : Circle =>
      (θ, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))) :=
    isConnected_range (by fun_prop)
  have hC : L.coreSet = ⋃ k, L.toFun k '' range fun θ : Circle =>
      (θ, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
    ext x
    simp only [coreSet, core, mem_ofPred_eq, mem_iUnion, ← range_comp, mem_range,
      Function.comp_apply, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [hC]
  exact L.isKnot_iff_isConnected_iUnion_image hS

end FramedLink

section FurtherChecks

open Set unitInterval Topology

section Link

variable {M : Type*} [TopologicalSpace M]

theorem IsLinkWithComponents.unique [T2Space M] {r r' : ℕ} {K : Set M}
    (h : IsLinkWithComponents r K) (h' : IsLinkWithComponents r' K) : r = r' := by
  obtain ⟨γ, hγ, rfl⟩ := h
  obtain ⟨γ', hγ', hr⟩ := h'
  have key : ∀ {m n : ℕ} (g : Fin m × Circle → Fin n × Circle), Continuous g →
      ∀ i θ, (g (i, θ)).1 = (g (i, 1)).1 := by
    intro m n g hg i θ
    have hc : IsPreconnected (range fun θ : Circle => (g (i, θ)).1) :=
      isPreconnected_range (by fun_prop)
    exact hc.subsingleton ⟨θ, rfl⟩ ⟨1, rfl⟩
  have hle : ∀ {m n : ℕ} (φ : (Fin m × Circle) ≃ₜ (Fin n × Circle)), m ≤ n := by
    intro m n φ
    have hl : Function.LeftInverse (fun j : Fin n => (φ.symm (j, 1)).1)
        (fun i : Fin m => (φ (i, 1)).1) := by
      intro i
      change (φ.symm ((φ (i, 1)).1, 1)).1 = i
      rw [← key φ.symm φ.symm.continuous (φ (i, 1)).1 (φ (i, 1)).2, Prod.mk.eta,
        φ.symm_apply_apply]
    simpa using Fintype.card_le_of_injective _ hl.injective
  let e : (Fin r × Circle) ≃ₜ (Fin r' × Circle) :=
    (hγ.toHomeomorph.trans (Homeomorph.setCongr hr.symm)).trans hγ'.toHomeomorph.symm
  exact le_antisymm (hle e) (hle e.symm)

theorem FramedLink.exists_isLinkWithComponents_coreSet [T2Space M] (L : FramedLink M) :
    ∃ r, IsLinkWithComponents r L.coreSet := by
  let e := (Fintype.equivFin L.ι).symm
  refine ⟨Fintype.card L.ι, fun p => L.core (e p.1) p.2, ?_, ?_⟩
  · have hc : Continuous fun p : Fin (Fintype.card L.ι) × Circle => L.core (e p.1) p.2 :=
      continuous_prod_of_discrete_left.mpr fun i => (L.core (e i)).continuous
    refine (hc.isClosedEmbedding ?_).isEmbedding
    rintro ⟨i, θ⟩ ⟨j, φ⟩ h
    have h' := @L.injective (e i, (θ, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)))
      (e j, (φ, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))) h
    simp only [Prod.mk.injEq] at h'
    exact Prod.ext (e.injective h'.1) h'.2.1
  · ext x
    constructor
    · rintro ⟨⟨i, θ⟩, rfl⟩
      exact ⟨e i, θ, rfl⟩
    · rintro ⟨k, θ, rfl⟩
      exact ⟨(e.symm k, θ), by simp⟩

end Link

section BoundaryFramedLink

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

theorem BoundaryFramedLink.finite_coreEnds (L : BoundaryFramedLink 𝓢 S) :
    {x | ∃ k, ∃ t ∈ ({0, 1} : Set I),
      L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x}.Finite := by
  have := L.fintypeκ
  refine (((Set.finite_univ (α := L.κ)).prod ((Set.finite_singleton (1 : I)).insert 0)).image
    fun p => L.arc p.1
      (p.2, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))).subset ?_
  rintro x ⟨k, t, ht, rfl⟩
  exact ⟨(k, t), ⟨Set.mem_univ _, ht⟩, rfl⟩

end BoundaryFramedLink

end FurtherChecks

namespace LinkBasicExample

open Set Topology

theorem circle_re_sq_add_im_sq (θ : Circle) : (θ : ℂ).re ^ 2 + (θ : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe θ
  rw [Complex.normSq_apply] at h
  nlinarith [h]

theorem norm_eq_one_of_re_sq_add_im_sq {w : ℂ} (h : w.re ^ 2 + w.im ^ 2 = 1) : ‖w‖ = 1 := by
  have h2 : ‖w‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [h]
  nlinarith [norm_nonneg w, h2]

theorem isLinkWithComponents_one_unknot :
    IsLinkWithComponents 1 {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} := by
  refine ⟨fun x => ((x.2 : ℂ), (0 : ℝ)), ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · exact (continuous_subtype_val.comp continuous_snd).prodMk continuous_const
    · rintro ⟨i, θ⟩ ⟨j, φ⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext (Subsingleton.elim _ _) (Subtype.ext h.1)
  · ext ⟨z, t⟩
    simp only [mem_range, mem_ofPred_eq, Prod.mk.injEq, Prod.exists]
    constructor
    · rintro ⟨i, θ, rfl, rfl⟩
      exact ⟨Circle.norm_coe θ, rfl⟩
    · rintro ⟨hz, rfl⟩
      exact ⟨0, (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Submonoid.unitSphere ℂ), rfl, rfl⟩

theorem not_isLinkWithComponents_two_unknot :
    ¬IsLinkWithComponents 2 {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} := by
  rintro ⟨γ, hγ, hr⟩
  obtain ⟨δ, hδ, hδr⟩ := isLinkWithComponents_one_unknot
  have hK : IsPreconnected (range δ) := by
    have : range δ = range (δ ∘ fun θ : Circle => ((0 : Fin 1), θ)) := by
      ext x
      constructor
      · rintro ⟨⟨i, θ⟩, rfl⟩
        exact ⟨θ, by simp [Subsingleton.elim i 0]⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨_, rfl⟩
    rw [this]
    exact isPreconnected_range (hδ.continuous.comp (by fun_prop))
  rw [hδr, ← hr, ← image_univ, hγ.isInducing.isPreconnected_image] at hK
  have h1 := hK.image _ (continuous_fst.continuousOn)
  have h0 : ((0 : Fin 2), (1 : Circle)).1 = (1, (1 : Circle)).1 :=
    h1.subsingleton ⟨_, mem_univ _, rfl⟩ ⟨((1 : Fin 2), (1 : Circle)), mem_univ _, rfl⟩
  exact absurd h0 (by decide)

theorem isLinkWithComponents_two_hopf :
    IsLinkWithComponents 2 ({p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} ∪
      {p : ℂ × ℝ | p.1.im = 0 ∧ (p.1.re - 1) ^ 2 + p.2 ^ 2 = 1}) := by
  let f : Fin 2 → Circle → ℂ × ℝ :=
    ![fun θ => ((θ : ℂ), 0), fun θ => (((1 + (θ : ℂ).re : ℝ) : ℂ), (θ : ℂ).im)]
  refine ⟨fun x => f x.1 x.2, ?_, ?_⟩
  · refine (Continuous.isClosedEmbedding ?_ ?_).isEmbedding
    · refine continuous_prod_of_discrete_left.mpr fun i => ?_
      fin_cases i
      · exact (continuous_subtype_val).prodMk continuous_const
      · exact (Complex.continuous_ofReal.comp
          (continuous_const.add (Complex.continuous_re.comp continuous_subtype_val))).prodMk
          (Complex.continuous_im.comp continuous_subtype_val)
    · rintro ⟨i, θ⟩ ⟨j, φ⟩ h
      have hθ := circle_re_sq_add_im_sq θ
      have hφ := circle_re_sq_add_im_sq φ
      fin_cases i <;> fin_cases j <;>
        simp only [f, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.mk.injEq] at h ⊢
      · exact ⟨trivial, Subtype.ext h.1⟩
      · have hre := congrArg Complex.re h.1
        have him := congrArg Complex.im h.1
        simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
        rw [him, hre] at hθ
        rw [← h.2] at hφ
        have hr : (φ : ℂ).re = -1 / 2 := by nlinarith
        rw [hr] at hφ
        norm_num at hφ
      · have hre := congrArg Complex.re h.1
        have him := congrArg Complex.im h.1
        simp only [Complex.ofReal_re, Complex.ofReal_im] at hre him
        rw [← him, ← hre] at hφ
        rw [h.2] at hθ
        have hr : (θ : ℂ).re = -1 / 2 := by nlinarith
        rw [hr] at hθ
        norm_num at hθ
      · have hre := congrArg Complex.re h.1
        simp only [Complex.ofReal_re] at hre
        exact ⟨trivial, Subtype.ext (Complex.ext (by linarith) h.2)⟩
  · ext ⟨z, t⟩
    constructor
    · rintro ⟨⟨i, θ⟩, h⟩
      fin_cases i <;>
        simp only [f, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact Or.inl ⟨Circle.norm_coe θ, rfl⟩
      · refine Or.inr ⟨Complex.ofReal_im _, ?_⟩
        simp only [Complex.ofReal_re]
        nlinarith [circle_re_sq_add_im_sq θ]
    · rintro (⟨hz, ht⟩ | ⟨hz, ht⟩)
      · refine ⟨((0 : Fin 2), (⟨z, mem_sphere_zero_iff_norm.2 hz⟩ : Submonoid.unitSphere ℂ)), ?_⟩
        simp only at ht
        simp [f, ht]
      · have hw : ((z.re - 1 : ℝ) + (t : ℂ) * Complex.I).re ^ 2 +
            ((z.re - 1 : ℝ) + (t : ℂ) * Complex.I).im ^ 2 = 1 := by
          simpa using ht
        refine ⟨((1 : Fin 2), (⟨_, mem_sphere_zero_iff_norm.2
          (norm_eq_one_of_re_sq_add_im_sq hw)⟩ : Submonoid.unitSphere ℂ)), ?_⟩
        simp only at hz
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp [f, hz]

theorem not_isLinkWithComponents_one_hopf :
    ¬IsLinkWithComponents 1 ({p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} ∪
      {p : ℂ × ℝ | p.1.im = 0 ∧ (p.1.re - 1) ^ 2 + p.2 ^ 2 = 1}) := by
  rintro ⟨γ, hγ, hr⟩
  have hK : IsPreconnected (range γ) := by
    have : range γ = range (γ ∘ fun θ : Circle => ((0 : Fin 1), θ)) := by
      ext x
      constructor
      · rintro ⟨⟨i, θ⟩, rfl⟩
        exact ⟨θ, by simp [Subsingleton.elim i 0]⟩
      · rintro ⟨θ, rfl⟩
        exact ⟨_, rfl⟩
    rw [this]
    exact isPreconnected_range (hγ.continuous.comp (by fun_prop))
  rw [hr] at hK
  have hA : IsClosed {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  have hB : IsClosed {p : ℂ × ℝ | p.1.im = 0 ∧ (p.1.re - 1) ^ 2 + p.2 ^ 2 = 1} :=
    (isClosed_eq (by fun_prop) continuous_const).inter (isClosed_eq (by fun_prop) continuous_const)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hK _ _ hA hB subset_rfl (by
    ext ⟨z, t⟩
    simp only [mem_inter_iff, mem_union, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    rintro ⟨-, ⟨hz, rfl⟩, ⟨hi, hr⟩⟩
    have h2 : z.re ^ 2 + z.im ^ 2 = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      nlinarith [this]
    rw [hi] at h2
    nlinarith [h2, hr]) with h | h
  · have h2 : ((2 : ℂ), (0 : ℝ)) ∈ {p : ℂ × ℝ | ‖p.1‖ = 1 ∧ p.2 = 0} :=
      h (Or.inr ⟨by simp, by norm_num⟩)
    norm_num at h2
  · have h2 : ((-1 : ℂ), (0 : ℝ)) ∈ {p : ℂ × ℝ | p.1.im = 0 ∧ (p.1.re - 1) ^ 2 + p.2 ^ 2 = 1} :=
      h (Or.inl ⟨by simp, rfl⟩)
    norm_num at h2

theorem not_isLinkWithComponents_point :
    ¬∃ r, IsLinkWithComponents r ({0} : Set (ℂ × ℝ)) := by
  rintro ⟨r, γ, hγ, hr⟩
  cases r with
  | zero =>
    obtain ⟨x, -⟩ := (hr ▸ mem_singleton (0 : ℂ × ℝ) : (0 : ℂ × ℝ) ∈ range γ)
    exact x.1.elim0
  | succ n =>
    let c : Circle := (⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩ : Submonoid.unitSphere ℂ)
    have h1 : γ (0, 1) ∈ ({0} : Set (ℂ × ℝ)) := hr ▸ mem_range_self _
    have h2 : γ (0, c) ∈ ({0} : Set (ℂ × ℝ)) := hr ▸ mem_range_self _
    have h := hγ.injective (h1.trans h2.symm)
    have h' : (1 : ℂ) = -1 := congrArg (fun x : Fin (n + 1) × Circle => ((x.2 : Circle) : ℂ)) h
    norm_num at h'

end LinkBasicExample

namespace LinkBasicCylinderTraces

open scoped MatrixGroups

def upperUnipotent : SL(2, ℤ) :=
  ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

def lowerUnipotent : SL(2, ℤ) :=
  ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

def standardRep : FreeGroup (Fin 2) →* SL(2, ℤ) :=
  FreeGroup.lift ![upperUnipotent, lowerUnipotent]

theorem negTraceProd_standardRep :
    negTraceProd ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]
      standardRep = -12 := by
  have ha : (standardRep (FreeGroup.of 0) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    rw [standardRep, FreeGroup.lift_apply_of]
    rfl
  have hb : (standardRep (FreeGroup.of 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := by
    rw [standardRep, FreeGroup.lift_apply_of]
    rfl
  simp only [negTraceProd, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_mul,
    Matrix.SpecialLinearGroup.coe_mul, ha, hb, Matrix.trace_fin_two, Matrix.mul_fin_two]
  norm_num

theorem negTraceProd_standardRep_ne_one :
    negTraceProd ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]
      standardRep ≠
    negTraceProd ![FreeGroup.of 0, FreeGroup.of 1, FreeGroup.of 0 * FreeGroup.of 1]
      (1 : FreeGroup (Fin 2) →* SL(2, ℤ)) := by
  rw [negTraceProd_standardRep]
  simp only [negTraceProd, Fin.prod_univ_three, MonoidHom.one_apply,
    Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- One loop contributes minus its trace: for `a` and the standard representation, `-2`. -/
theorem negTraceProd_standardRep_single :
    negTraceProd ![FreeGroup.of 0] standardRep = -2 := by
  have ha : (standardRep (FreeGroup.of 0) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    rw [standardRep, FreeGroup.lift_apply_of]
    rfl
  simp only [negTraceProd, Finset.univ_unique, Finset.prod_singleton, Matrix.cons_val_fin_one, ha,
    Matrix.trace_fin_two]
  norm_num

/-- Two loops: the two signs cancel; for `a`, `ab` and the standard representation the value is
`2 * 3 = 6`. -/
theorem negTraceProd_standardRep_pair :
    negTraceProd ![FreeGroup.of 0, FreeGroup.of 0 * FreeGroup.of 1] standardRep = 6 := by
  have ha : (standardRep (FreeGroup.of 0) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 1; 0, 1] := by
    rw [standardRep, FreeGroup.lift_apply_of]
    rfl
  have hb : (standardRep (FreeGroup.of 1) : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 1, 1] := by
    rw [standardRep, FreeGroup.lift_apply_of]
    rfl
  simp only [negTraceProd, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul,
    Matrix.SpecialLinearGroup.coe_mul, ha, hb, Matrix.trace_fin_two, Matrix.mul_fin_two]
  norm_num

variable {π ι κ R : Type*} [Group π] [Fintype ι] [Fintype κ] [CommRing R]

/-- The empty family of loops has the value `1`. -/
theorem negTraceProd_of_isEmpty [IsEmpty ι] (Γ : ι → π) (ρ : π →* SL(2, R)) :
    negTraceProd Γ ρ = 1 :=
  Finset.prod_of_isEmpty _

/-- The value over a disjoint union of two families is the product of the two values. -/
theorem negTraceProd_sumElim (Γ : ι → π) (Γ' : κ → π) (ρ : π →* SL(2, R)) :
    negTraceProd (Sum.elim Γ Γ') ρ = negTraceProd Γ ρ * negTraceProd Γ' ρ :=
  Fintype.prod_sum_type _

theorem negTraceProd_congr (Γ : ι → π) (e : κ ≃ ι) (ρ : π →* SL(2, R)) :
    negTraceProd (Γ ∘ e) ρ = negTraceProd Γ ρ :=
  e.prod_comp fun i => -Matrix.trace (ρ (Γ i) : Matrix (Fin 2) (Fin 2) R)

theorem negTraceProd_conj (Γ g : ι → π) (ρ : π →* SL(2, R)) :
    negTraceProd (fun i => g i * Γ i * (g i)⁻¹) ρ = negTraceProd Γ ρ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [map_mul, map_mul, map_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_mul]

theorem negTraceProd_inv (Γ : ι → π) (s : ι → Bool) (ρ : π →* SL(2, R)) :
    negTraceProd (fun i => if s i then (Γ i)⁻¹ else Γ i) ρ = negTraceProd Γ ρ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  dsimp only
  split_ifs
  · rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
      Matrix.trace_fin_two, Matrix.trace_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.empty_val', Matrix.cons_val_fin_one]
    ring
  · rfl

theorem negTraceProd_conj_rep (Γ : ι → π) (ρ : π →* SL(2, R)) (g : SL(2, R)) :
    negTraceProd Γ ((MulAut.conj g).toMonoidHom.comp ρ) = negTraceProd Γ ρ := by
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.trace_mul_comm,
    ← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]

/-- The trivial loop has the value `-2`, whatever the representation: the value `-A² - A⁻²` of
a trivial circle at `A = -1`. -/
theorem negTraceProd_one (ρ : π →* SL(2, R)) : negTraceProd ![(1 : π)] ρ = -2 := by
  simp only [negTraceProd, Finset.univ_unique, Finset.prod_singleton, Matrix.cons_val_fin_one,
    map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.trace_one, Fintype.card_fin]
  norm_num

/-- The skein relation at `A = -1`: the values on the loop `ab`, on the loop `ab⁻¹` and on the
two loops `a`, `b` add up to zero, for all loops and all representations.  This is the identity
`tr X * tr Y = tr (X * Y) + tr (X * Y⁻¹)` of `SL(2, R)`, and the three terms cancel because each
loop carries its own sign. -/
theorem negTraceProd_mul_add_mul_inv (a b : π) (ρ : π →* SL(2, R)) :
    negTraceProd ![a * b] ρ + negTraceProd ![a * b⁻¹] ρ + negTraceProd ![a, b] ρ = 0 := by
  simp only [negTraceProd, Finset.univ_unique, Finset.prod_singleton, Matrix.cons_val_fin_one,
    Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_inv,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val', Matrix.empty_val']
  ring

/-- The source's `n_Γ` as a function on the characters: for a complex representation `ρ` the
value `negTraceProd Γ ρ` is the value, at the character of `ρ`, of the product of the negatives
of the trace functions of the loops. -/
theorem negTraceProd_eq_prod_neg_traceFunction (Γ : ι → π) (ρ : π →* SL(2, ℂ)) :
    negTraceProd Γ ρ =
      (∏ i, -CharacterVariety.traceFunction (Γ i)) (CharacterVariety.characterMapB ρ) := by
  rw [Finset.prod_apply]
  rfl

/-- The source's `n_Γ` is an element of the coordinate ring of the characters: the product of
the negatives of the trace functions of the loops lies in the algebra which the trace functions
generate. -/
theorem prod_neg_traceFunction_mem_characterCoordinateRing (Γ : ι → π) :
    (∏ i, -CharacterVariety.traceFunction (Γ i)) ∈ CharacterVariety.characterCoordinateRing π :=
  Subalgebra.prod_mem _ fun i _ => Subalgebra.neg_mem _ (Algebra.subset_adjoin ⟨Γ i, rfl⟩)

/-- The value depends on a complex representation only through its character. -/
theorem negTraceProd_eq_of_character_eq (Γ : ι → π) {ρ ρ' : π →* SL(2, ℂ)}
    (h : CharacterVariety.character ρ = CharacterVariety.character ρ') :
    negTraceProd Γ ρ = negTraceProd Γ ρ' := by
  rw [negTraceProd_eq_prod_neg_traceFunction, negTraceProd_eq_prod_neg_traceFunction]
  exact congrArg _ (Subtype.ext h)

/-- One loop, with the terms of the tests above written out: the trace function of `g`, taken
at the character of a complex representation `ρ`, is the trace of the matrix `ρ g`, and the
value on the single loop `g` is its negative. -/
theorem negTraceProd_single_eq_neg_traceFunction (g : π) (ρ : π →* SL(2, ℂ)) :
    CharacterVariety.traceFunction g (CharacterVariety.characterMapB ρ) =
        Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) ℂ) ∧
      negTraceProd ![g] ρ =
        -CharacterVariety.traceFunction g (CharacterVariety.characterMapB ρ) := by
  refine ⟨rfl, ?_⟩
  simp only [negTraceProd, Finset.univ_unique, Finset.prod_singleton, Matrix.cons_val_fin_one]
  rfl

/-- The source's `n_Γ`, an element of the coordinate ring: exactly one function on the
characters takes the value `negTraceProd Γ ρ` at the character of every complex representation
`ρ`, and it lies in the coordinate ring, the algebra which the trace functions generate. -/
theorem existsUnique_mem_characterCoordinateRing_negTraceProd (Γ : ι → π) :
    ∃! n : CharacterVariety.characterSet π → ℂ,
      n ∈ CharacterVariety.characterCoordinateRing π ∧
        ∀ ρ : π →* SL(2, ℂ), negTraceProd Γ ρ = n (CharacterVariety.characterMapB ρ) := by
  refine ⟨∏ i, -CharacterVariety.traceFunction (Γ i),
    ⟨prod_neg_traceFunction_mem_characterCoordinateRing Γ,
      negTraceProd_eq_prod_neg_traceFunction Γ⟩, fun n hn => funext fun χ => ?_⟩
  obtain ⟨ρ, hρ⟩ := χ.2
  have hχ : χ = CharacterVariety.characterMapB ρ := Subtype.ext hρ.symm
  rw [hχ, ← hn.2 ρ, ← negTraceProd_eq_prod_neg_traceFunction]

end LinkBasicCylinderTraces

namespace SurfaceFramedLink

open Set Topology unitInterval

theorem not_injective_circle_real (g : Circle → ℝ) (hg : Continuous g) :
    ¬Function.Injective g := by
  intro hinj
  let c : Circle := (⟨-1, mem_sphere_zero_iff_norm.2 (by simp)⟩ : Submonoid.unitSphere ℂ)
  have hcc : c * c = 1 := Circle.ext (by
    change (-1 : ℂ) * -1 = 1
    norm_num)
  have hc1 : c ≠ 1 := by
    intro h
    have h' : (-1 : ℂ) = 1 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h'
  have hgc : Continuous fun x : Circle => g (c * x) := hg.comp (continuous_const.mul continuous_id)
  have key : ∃ x, g x = g (c * x) := by
    rcases le_total (g 1) (g c) with h | h
    · exact intermediate_value_univ₂ (a := 1) (b := c) hg hgc (by simpa using h)
        (by simpa [hcc] using h)
    · exact intermediate_value_univ₂ (a := c) (b := 1) hg hgc (by simpa [hcc] using h)
        (by simpa using h)
  obtain ⟨x, hx⟩ := key
  exact hc1 (mul_right_cancel ((hinj hx).symm.trans (one_mul x).symm))

theorem not_isTrivialCurve_cylinderCore :
    ¬Surface.BoundsDisk (range fun θ : Circle => (θ, (0 : ℝ))) := by
  rintro ⟨e, he, himg⟩
  have hm : ∀ z : ℂ, 0 < max 1 ‖z‖ := fun z => lt_of_lt_of_le one_pos (le_max_left _ _)
  have hball : ∀ z : ℂ, (max 1 ‖z‖)⁻¹ • z ∈ (Metric.closedBall (0 : ℂ) 1) := fun z => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hm z),
      inv_mul_le_iff₀ (hm z), mul_one]
    exact le_max_right _ _
  have hcont : Continuous fun z : ℂ => (max 1 ‖z‖)⁻¹ • z :=
    ((continuous_const.max continuous_norm).inv₀ fun z => (hm z).ne').smul continuous_id
  let r : C(ℂ, (Metric.closedBall (0 : ℂ) 1)) :=
    ⟨fun z => ⟨_, hball z⟩, hcont.subtype_mk hball⟩
  let f : C(ℂ, Circle) := ⟨fun z => (e (r z)).1, (he.continuous.comp r.continuous).fst⟩
  obtain ⟨F, -, hF⟩ := (Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f 0
    (Circle.exp_surjective (f 0)).choose (Circle.exp_surjective (f 0)).choose_spec).exists
  let d : Circle → (Metric.closedBall (0 : ℂ) 1) :=
    fun θ => ⟨θ, mem_closedBall_zero_iff.2 (Circle.norm_coe θ).le⟩
  have hrd : ∀ θ : Circle, r θ = d θ := fun θ => Subtype.ext (by
    change (max 1 ‖(θ : ℂ)‖)⁻¹ • (θ : ℂ) = θ
    simp [Circle.norm_coe])
  have h2 : ∀ θ : Circle, e (d θ) = ((e (d θ)).1, 0) := by
    intro θ
    have hθ : e (d θ) ∈ range fun φ : Circle => (φ, (0 : ℝ)) :=
      himg ▸ ⟨d θ, show ‖(θ : ℂ)‖ = 1 from Circle.norm_coe θ, rfl⟩
    obtain ⟨φ, hφ⟩ := hθ
    rw [← hφ]
  refine not_injective_circle_real (fun θ => F θ) (F.continuous.comp continuous_subtype_val)
    fun θ θ' h => ?_
  have hf : f θ = f θ' :=
    calc f θ = Circle.exp (F θ) := (congrFun hF θ).symm
      _ = Circle.exp (F θ') := by rw [show F θ = F θ' from h]
      _ = f θ' := congrFun hF θ'
  have hf' : (e (d θ)).1 = (e (d θ')).1 := by
    have := hf
    simp only [f, ContinuousMap.coe_mk, hrd] at this
    exact this
  have hd : d θ = d θ' := he.injective (by rw [h2 θ, h2 θ', hf'])
  exact Circle.ext (congrArg (fun z : (Metric.closedBall (0 : ℂ) 1) => (z : ℂ)) hd)

theorem range_core_cylinderKnot (k : cylinderKnot.ι) :
    range (core cylinderKnot k) = range fun θ : Circle => (θ, (0 : ℝ)) := by
  congr 1
  funext θ
  refine Prod.ext rfl ?_
  change (0 : ℝ) + (1 / 2 - 1 / 2) = 0
  norm_num

variable {F : Type*} [TopologicalSpace F]

/-- Vertical bands over disjoint annuli in a Hausdorff space form a curve exactly when there is
one annulus and the core sits at level `0`. -/
theorem isCurve_verticalLink_iff [T2Space F] {ι : Type} [Fintype ι] (A : ι → C(Circle × I, F))
    (hA : Function.Injective fun p : ι × (Circle × I) => A p.1 p.2) (h : ι → C(Circle, ℝ))
    (hh : ∀ k θ, |h k θ| ≤ 1 / 4) :
    IsCurve (verticalLink A hA h hh) ↔ Fintype.card ι = 1 ∧ ∀ k θ, h k θ = 0 := by
  constructor
  · rintro ⟨h₁, -, h₃, -⟩
    exact ⟨h₁, fun k θ => (height_verticalLink A hA h hh k θ).symm.trans (h₃ k θ)⟩
  · rintro ⟨h₁, h₃⟩
    exact ⟨h₁, isVertical_verticalLink A hA h hh,
      fun k θ => (height_verticalLink A hA h hh k θ).trans (h₃ k θ),
      isSimpleClosedCurve_range_core_verticalLink A hA h hh⟩

/-- The framed knot determined by a simple closed curve: the middle circle of any annulus in a
Hausdorff space is the core of a curve of the thickening. -/
theorem exists_isCurve_of_annulus [T2Space F] (A : C(Circle × I, F))
    (hA : Function.Injective A) :
    ∃ L : FramedLink (F × Ioo (-1 : ℝ) 1), IsCurve L ∧
      ∀ k, range (core L k) = range fun θ => A (θ, ⟨1 / 2, by norm_num, by norm_num⟩) :=
  ⟨verticalLink (fun _ : Unit => A) (fun _ _ e => Prod.ext rfl (hA e)) (fun _ => .const _ 0)
      (fun _ _ => by simp only [ContinuousMap.const_apply, abs_zero]; norm_num),
    (isCurve_verticalLink_iff _ _ _ _).2 ⟨Fintype.card_unit, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- The core of a curve is a simple closed curve of the surface placed at the single level `0`
of the thickening. -/
theorem IsCurve.coreSet_eq {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (hL : IsCurve L) (k : L.ι) :
    L.coreSet = range (core L k) ×ˢ {x : Ioo (-1 : ℝ) 1 | (x : ℝ) = 0} := by
  obtain ⟨h₁, -, h₃, -⟩ := hL
  have hk : ∀ j, j = k := fun j =>
    (Fintype.card_le_one_iff_subsingleton.1 h₁.le).elim j k
  ext x
  constructor
  · rintro ⟨j, θ, rfl⟩
    rw [hk j]
    exact ⟨⟨θ, rfl⟩, h₃ k θ⟩
  · rintro ⟨⟨θ, hθ⟩, hx⟩
    exact ⟨k, θ, Prod.ext hθ (Subtype.ext ((h₃ k θ).trans hx.symm))⟩

/-- The projection of the core of a curve to the surface is a simple closed curve. -/
theorem IsCurve.isSimpleClosedCurve_fst_coreSet {L : FramedLink (F × Ioo (-1 : ℝ) 1)}
    (hL : IsCurve L) : Surface.IsSimpleClosedCurve (Prod.fst '' L.coreSet) := by
  obtain ⟨k, -⟩ := Fintype.card_eq_one_iff.1 hL.1
  have hk := hL.2.2.2 k
  have h0 : ({x : Ioo (-1 : ℝ) 1 | (x : ℝ) = 0}).Nonempty := ⟨⟨0, by norm_num, by norm_num⟩, rfl⟩
  rwa [hL.coreSet_eq k, fst_image_prod _ h0]

/-- The framing of a curve points along the thickening direction: its ribbon stands over the
simple closed curve. -/
theorem IsCurve.ribbon_subset {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (hL : IsCurve L) (k : L.ι) :
    L.ribbon ⊆ range (core L k) ×ˢ univ := by
  obtain ⟨h₁, h₂, -, -⟩ := hL
  rintro x ⟨j, θ, s, rfl⟩
  rw [(Fintype.card_le_one_iff_subsingleton.1 h₁.le).elim j k]
  exact ⟨⟨θ, (h₂ k θ s).symm⟩, mem_univ _⟩

/-- The level of a curve is immaterial up to isotopy: a framed knot with the vertical framing
whose core is a simple closed curve at one level `c` of the thickening, whatever `c` is, is
isotopic to a curve, which lies at level `0` over the same simple closed curve of the surface. -/
theorem exists_isCurve_isotopic_of_level {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (hk : L.IsKnot)
    (hv : IsVertical L) {c : ℝ}
    (hc : ∀ k θ, ((L.toFun k (θ, ⟨1 / 2, by norm_num, by norm_num⟩,
      ⟨1 / 2, by norm_num, by norm_num⟩)).2 : ℝ) = c)
    (hs : ∀ k, Surface.IsSimpleClosedCurve (range (core L k))) :
    ∃ L' : FramedLink (F × Ioo (-1 : ℝ) 1), IsCurve L' ∧ L.Isotopic L' ∧
      Prod.fst '' L'.coreSet = Prod.fst '' L.coreSet := by
  obtain ⟨k₀, -⟩ := Fintype.card_eq_one_iff.1 hk
  have hcm : c ∈ Ioo (-1 : ℝ) 1 := hc k₀ 1 ▸ (L.toFun k₀ _).2.2
  refine ⟨shiftLevel ⟨c, hcm⟩ L, ⟨hk, hv, fun k θ => ?_, hs⟩, isotopic_shiftLevel _ L, ?_⟩
  · exact (congrArg (levelMap c) (hc k θ)).trans (levelMap_self c)
  · ext x
    constructor
    · rintro ⟨_, ⟨k, θ, rfl⟩, rfl⟩
      exact ⟨_, ⟨k, θ, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨k, θ, rfl⟩, rfl⟩
      exact ⟨_, ⟨k, θ, rfl⟩, rfl⟩

/-- For instance, the vertical band over an annulus at a constant level `c ≠ 0` is not a curve,
and it is isotopic to one. -/
theorem not_isCurve_and_exists_isotopic_verticalLink_const [T2Space F] (A : C(Circle × I, F))
    (hA : Function.Injective A) {c : ℝ} (hc : |c| ≤ 1 / 4) (hc0 : c ≠ 0) :
    ¬IsCurve (verticalLink (fun _ : Unit => A) (fun _ _ e => Prod.ext rfl (hA e))
        (fun _ => .const _ c) fun _ _ => hc) ∧
      ∃ L' : FramedLink (F × Ioo (-1 : ℝ) 1), IsCurve L' ∧
        (verticalLink (fun _ : Unit => A) (fun _ _ e => Prod.ext rfl (hA e))
          (fun _ => .const _ c) fun _ _ => hc).Isotopic L' := by
  refine ⟨fun h => hc0 (((isCurve_verticalLink_iff _ _ _ _).1 h).2 () 1), ?_⟩
  obtain ⟨L', h₁, h₂, -⟩ := exists_isCurve_isotopic_of_level
    (L := verticalLink (fun _ : Unit => A) (fun _ _ e => Prod.ext rfl (hA e))
      (fun _ => .const _ c) fun _ _ => hc) (c := c) Fintype.card_unit
    (isVertical_verticalLink _ _ _ _) (fun k θ => height_verticalLink _ _ _ _ k θ)
    (isSimpleClosedCurve_range_core_verticalLink _ _ _ _)
  exact ⟨L', h₁, h₂⟩

theorem isCurve_cylinderKnot : IsCurve cylinderKnot :=
  (isCurve_verticalLink_iff _ _ _ _).2 ⟨Fintype.card_unit, fun _ _ => rfl⟩

/-- Two parallel circles form a link of two components, not a curve. -/
theorem not_isCurve_cylinderPair : ¬IsCurve cylinderPair := fun hc =>
  absurd ((isCurve_verticalLink_iff _ _ _ _).1 hc).1 (by simp)

/-- A knot that does not stay at one level of the thickening is not a curve. -/
theorem not_isCurve_tiltedCylinderKnot : ¬IsCurve tiltedCylinderKnot := fun hc => by
  have e := ((isCurve_verticalLink_iff _ _ _ _).1 hc).2 ()
    (⟨Complex.I, mem_sphere_zero_iff_norm.2 (by simp)⟩ : Submonoid.unitSphere ℂ)
  have e' : Complex.I.im / 4 = 0 := e
  norm_num at e'

/-- A band lying flat in the surface is not the vertical framing. -/
theorem not_isCurve_flatCylinderKnot : ¬IsCurve flatCylinderKnot := fun hc =>
  not_isVertical_flatCylinderKnot hc.2.1

theorem not_isTrivialKnot_cylinderKnot : ¬IsTrivialKnot cylinderKnot := fun h =>
  not_isTrivialCurve_cylinderCore (range_core_cylinderKnot () ▸ h.2 ())

/-- The core circle of the cylinder, with its vertical band, is a framed knot. -/
theorem isKnot_cylinderKnot : cylinderKnot.IsKnot :=
  Fintype.card_unit

/-- Two parallel circles form a framed link with two components, which is not a framed knot. -/
theorem not_isKnot_cylinderPair : ¬cylinderPair.IsKnot := fun h =>
  absurd ((Fintype.card_fin 2).symm.trans h) (by decide)

/-- The framed link without components is not a framed knot: its underlying set is empty, and
the empty set is not connected. -/
theorem not_isKnot_verticalLink_empty :
    ¬(verticalLink (F := Circle × ℝ) (fun k : Empty => k.elim) (fun p => p.1.elim)
      (fun k => k.elim) fun k => k.elim).IsKnot := fun h =>
  absurd (Fintype.card_eq_zero (α := Empty) ▸ h : (0 : ℕ) = 1) (by decide)

end SurfaceFramedLink

/-! ### Free homotopy classes of unoriented loops -/

namespace UnorientedConjClassesSanity

variable {G : Type*} [Group G]

/-- The class of a group element: the loop up to free homotopy and reversal. -/
def mk (w : G) : UnorientedConjClasses G := Quot.mk _ w

/-- Every class is the class of a group element. -/
theorem mk_surjective : Function.Surjective (mk : G → UnorientedConjClasses G) :=
  Quot.mk_surjective

/-- Conjugate elements have conjugate inverses. -/
theorem isConj_inv_inv {a b : G} (h : IsConj a b) : IsConj a⁻¹ b⁻¹ := by
  obtain ⟨c, hc⟩ := isConj_iff.1 h
  exact isConj_iff.2 ⟨c, by rw [← hc]; group⟩

/-- The two generating identifications, inversion and conjugation. -/
theorem sound {w w' : G} (h : w' = w⁻¹ ∨ IsConj w w') : mk w = mk w' :=
  Quot.sound h

/-- Two elements have the same class exactly when the second is conjugate to the first or to
its inverse: a free loop up to reversal of its direction. -/
theorem mk_eq_mk_iff (w w' : G) : mk w = mk w' ↔ IsConj w w' ∨ IsConj w⁻¹ w' := by
  constructor
  · intro h
    have hE := Quot.eqvGen_exact h
    clear h
    induction hE with
    | rel a b hab =>
      rcases hab with rfl | hab
      · exact Or.inr (IsConj.refl _)
      · exact Or.inl hab
    | refl a => exact Or.inl (IsConj.refl a)
    | symm a b _ ih =>
      rcases ih with h | h
      · exact Or.inl h.symm
      · exact Or.inr (by simpa using isConj_inv_inv h.symm)
    | trans a b c _ _ ih1 ih2 =>
      rcases ih1 with h1 | h1 <;> rcases ih2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr ((isConj_inv_inv h1).trans h2)
      · exact Or.inr (h1.trans h2)
      · exact Or.inl (by simpa using (isConj_inv_inv h1).trans h2)
  · rintro (h | h)
    · exact sound (Or.inr h)
    · exact (sound (Or.inl rfl)).trans (sound (Or.inr h))

/-- Reversal: an element and its inverse have the same class. -/
theorem mk_inv (w : G) : mk w⁻¹ = mk w :=
  (sound (Or.inl rfl)).symm

/-- Change of base point: conjugate elements have the same class. -/
theorem mk_conj (g w : G) : mk (g * w * g⁻¹) = mk w :=
  (sound (Or.inr (isConj_iff.2 ⟨g, rfl⟩))).symm

/-- The class of a product does not depend on the order of the factors. -/
theorem mk_mul_comm (a b : G) : mk (a * b) = mk (b * a) := by
  have h := mk_conj b (a * b)
  rw [show b * (a * b) * b⁻¹ = b * a by group] at h
  exact h.symm

/-- The class of the constant loop contains the identity alone. -/
theorem mk_eq_mk_one_iff (w : G) : mk w = mk 1 ↔ w = 1 := by
  rw [mk_eq_mk_iff]
  constructor
  · rintro (h | h)
    · exact isConj_one_left.1 h
    · exact inv_eq_one.1 (isConj_one_left.1 h)
  · rintro rfl
    exact Or.inl (IsConj.refl 1)

/-- In a commutative group the classes are the pairs `{a, a⁻¹}`. -/
theorem mk_eq_mk_iff_of_comm {A : Type*} [CommGroup A] (a b : A) :
    mk a = mk b ↔ b = a ∨ b = a⁻¹ := by
  rw [mk_eq_mk_iff, isConj_iff_eq, isConj_iff_eq]
  exact or_congr eq_comm eq_comm

/-- The free group on one generator, `π₁` of a solid torus: the classes are the winding numbers
up to sign. -/
theorem mk_ofAdd_eq_iff (m n : ℤ) :
    mk (Multiplicative.ofAdd m) = mk (Multiplicative.ofAdd n) ↔ m.natAbs = n.natAbs := by
  rw [mk_eq_mk_iff_of_comm, Int.natAbs_eq_natAbs_iff]
  constructor
  · rintro (h | h)
    · exact Or.inl (Multiplicative.ofAdd.injective h).symm
    · exact Or.inr (neg_eq_iff_eq_neg.1 (Multiplicative.ofAdd.injective h).symm)
  · rintro (h | h)
    · exact Or.inl (congrArg _ h.symm)
    · exact Or.inr (by rw [h]; simp)

/-- A homomorphism to a commutative group is constant on classes up to inversion. -/
theorem map_eq_or_eq_inv_of_mk_eq {A : Type*} [CommGroup A] (f : G →* A) {w w' : G}
    (h : mk w = mk w') : f w' = f w ∨ f w' = (f w)⁻¹ := by
  rcases (mk_eq_mk_iff w w').1 h with h | h
  · obtain ⟨c, hc⟩ := isConj_iff.1 h
    left
    rw [← hc]
    simp
  · obtain ⟨c, hc⟩ := isConj_iff.1 h
    right
    rw [← hc]
    simp

/-- In the free group on `a₀, a₁`, the group of a handlebody of genus two, the loops `a₀ a₁`
and `a₁ a₀` are freely homotopic, and `a₀`, `a₀⁻¹` differ only in direction. -/
theorem freeGroup_mk_mul_comm :
    mk (FreeGroup.of (0 : Fin 2) * FreeGroup.of 1) = mk (FreeGroup.of 1 * FreeGroup.of 0) ∧
      mk (FreeGroup.of (0 : Fin 2))⁻¹ = mk (FreeGroup.of 0) :=
  ⟨mk_mul_comm _ _, mk_inv _⟩

/-- In the free group on `a₀, a₁` the generators `a₀` and `a₁` have different classes, and so
do `a₀` and `a₀²`. -/
theorem freeGroup_mk_ne :
    mk (FreeGroup.of (0 : Fin 2)) ≠ mk (FreeGroup.of 1) ∧
      mk (FreeGroup.of (0 : Fin 2)) ≠ mk (FreeGroup.of 0 ^ 2) := by
  have key : ∀ w w' : FreeGroup (Fin 2), mk w = mk w' →
      FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0)) w' =
          FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0)) w ∨
        FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0)) w' =
          (FreeGroup.lift (fun i : Fin 2 => Multiplicative.ofAdd (if i = 0 then (1 : ℤ) else 0))
            w)⁻¹ :=
    fun w w' h => map_eq_or_eq_inv_of_mk_eq _ h
  constructor
  · intro h
    have h1 := key _ _ h
    simp only [FreeGroup.lift_apply_of] at h1
    revert h1
    decide
  · intro h
    have h1 := key _ _ h
    simp only [map_pow, FreeGroup.lift_apply_of] at h1
    revert h1
    decide

/-- In the symmetric group on three letters the two transpositions `(0 1)` and `(1 2)` have the
same class, and a transposition and a three-cycle do not. -/
theorem perm_mk_swap :
    mk (Equiv.swap (0 : Fin 3) 1) = mk (Equiv.swap (1 : Fin 3) 2) ∧
      mk (Equiv.swap (0 : Fin 3) 1) ≠ mk (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2) := by
  constructor
  · exact (mk_eq_mk_iff _ _).2 (Or.inl (isConj_iff.2 ⟨Equiv.swap 0 2, by decide⟩))
  · intro h
    have h1 := map_eq_or_eq_inv_of_mk_eq (Equiv.Perm.sign (α := Fin 3)) h
    revert h1
    decide

/-- Counting the classes with a complete invariant. -/
theorem card_eq_card_of_forall_mk_eq_iff {α : Type*} [Fintype α] (f : G → α)
    (hs : Function.Surjective f) (hf : ∀ w w', mk w = mk w' ↔ f w = f w') :
    Nat.card (UnorientedConjClasses G) = Fintype.card α := by
  rw [← Nat.card_eq_fintype_card]
  refine Nat.card_congr (Equiv.ofBijective
    (Quot.lift f fun w w' h => (hf w w').1 (sound h)) ⟨?_, ?_⟩)
  · rintro ⟨w⟩ ⟨w'⟩ h
    exact (hf w w').2 h
  · intro a
    obtain ⟨w, rfl⟩ := hs a
    exact ⟨mk w, rfl⟩

/-- The cyclic group of order three has two classes, `{1}` and `{a, a⁻¹}`: without the
reversal there would be three. -/
theorem card_zmod_three : Nat.card (UnorientedConjClasses (Multiplicative (ZMod 3))) = 2 := by
  rw [card_eq_card_of_forall_mk_eq_iff (fun w : Multiplicative (ZMod 3) => decide (w = 1))
    (by decide) (fun w w' => by rw [mk_eq_mk_iff_of_comm]; revert w w'; decide)]
  rfl

/-- The symmetric group on three letters has three classes, those of the identity, of the
transpositions and of the three-cycles: without conjugation there would be five. -/
theorem card_perm_three : Nat.card (UnorientedConjClasses (Equiv.Perm (Fin 3))) = 3 := by
  rw [card_eq_card_of_forall_mk_eq_iff
    (fun w : Equiv.Perm (Fin 3) => (if w = 1 then 0 else if Equiv.Perm.sign w = 1 then 1 else 2 :
      Fin 3))
    (by decide) (fun w w' => by
      rw [mk_eq_mk_iff]
      simp only [isConj_iff]
      revert w w'
      decide)]
  rfl

/-- For the infinite cyclic group the classes are counted by the natural numbers, through the
absolute value of the winding number. -/
theorem nonempty_equiv_nat : Nonempty (UnorientedConjClasses (Multiplicative ℤ) ≃ ℕ) :=
  ⟨Equiv.ofBijective
    (Quot.lift (fun w : Multiplicative ℤ => (Multiplicative.toAdd w).natAbs) fun w w' h =>
      ((mk_ofAdd_eq_iff (Multiplicative.toAdd w) (Multiplicative.toAdd w')).1 (sound h)))
    ⟨by
      rintro ⟨w⟩ ⟨w'⟩ h
      exact (mk_ofAdd_eq_iff (Multiplicative.toAdd w) (Multiplicative.toAdd w')).2 h,
    fun n => ⟨mk (Multiplicative.ofAdd (n : ℤ)), Int.natAbs_natCast n⟩⟩⟩

end UnorientedConjClassesSanity

end

/-! ### The trivial knot -/

namespace SurfaceFramedLink

open Set Topology unitInterval

/-- The annulus `1/2 ≤ |z| ≤ 3/2` of the plane `ℂ`, with middle circle the unit circle. -/
noncomputable def planeAnnulus : C(Circle × I, ℂ) :=
  ⟨fun p => ((1 / 2 : ℝ) + (p.2 : ℝ)) • (p.1 : ℂ), by fun_prop⟩

theorem planeAnnulus_injective : Function.Injective planeAnnulus := by
  rintro ⟨θ, u⟩ ⟨θ', u'⟩ e
  have e' : ((1 / 2 : ℝ) + (u : ℝ)) • (θ : ℂ) = ((1 / 2 : ℝ) + (u' : ℝ)) • (θ' : ℂ) := e
  have hu : (0 : ℝ) < 1 / 2 + (u : ℝ) := by linarith [u.2.1]
  have hu' : (0 : ℝ) < 1 / 2 + (u' : ℝ) := by linarith [u'.2.1]
  have hn := congrArg norm e'
  rw [norm_smul, norm_smul, Circle.norm_coe, Circle.norm_coe, mul_one, mul_one,
    Real.norm_of_nonneg hu.le, Real.norm_of_nonneg hu'.le] at hn
  obtain rfl : u = u' := Subtype.ext (by linarith)
  obtain rfl : θ = θ' := Circle.ext (smul_right_injective ℂ hu.ne' e')
  rfl

/-- The unit circle of the plane at level `0` of the thickening `ℂ × (-1, 1)`, with its vertical
band: the boundary of the unit disk placed in one level. -/
noncomputable def planeUnknot : FramedLink (ℂ × Ioo (-1 : ℝ) 1) :=
  verticalLink (fun _ : Unit => planeAnnulus)
    (fun _ _ e => Prod.ext rfl (planeAnnulus_injective e)) (fun _ => .const _ 0)
    fun _ _ => by simp only [ContinuousMap.const_apply, abs_zero]; norm_num

/-- The boundary circle of the unit disk of the plane, with its vertical framing, is a trivial
knot. -/
theorem isTrivialKnot_planeUnknot : IsTrivialKnot planeUnknot := by
  refine ⟨(isCurve_verticalLink_iff _ _ _ _).2 ⟨Fintype.card_unit, fun _ _ => rfl⟩, fun k =>
    ⟨Subtype.val, IsEmbedding.subtypeVal, ?_⟩⟩
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨(w : ℂ), mem_sphere_zero_iff_norm.2 hw⟩, ?_⟩
    change ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • (w : ℂ) = w
    norm_num
  · rintro ⟨θ, rfl⟩
    have hθ : core planeUnknot k θ = (θ : ℂ) := by
      change ((1 / 2 : ℝ) + (1 / 2 : ℝ)) • (θ : ℂ) = θ
      norm_num
    rw [hθ]
    exact ⟨⟨θ, mem_closedBall_zero_iff.2 (Circle.norm_coe θ).le⟩, Circle.norm_coe θ, rfl⟩

/-- A trivial knot is a framed knot, and it is no simple diagram: simple diagrams have no
component bounding a disk. -/
theorem IsTrivialKnot.isKnot_and_not_isSimpleDiagram {F : Type*} [TopologicalSpace F]
    {L : FramedLink (F × Ioo (-1 : ℝ) 1)} (hL : IsTrivialKnot L) :
    L.IsKnot ∧ ¬ IsSimpleDiagram L := by
  refine ⟨hL.1.1, fun hs => ?_⟩
  obtain ⟨k⟩ : Nonempty L.ι := Fintype.card_pos_iff.1 (by rw [hL.1.1]; exact one_pos)
  exact hs.2.2 k (hL.2 k)

end SurfaceFramedLink

/-! ### Framed links with boundary: the two arcs across the strip -/

noncomputable section

namespace BoundaryFramedLinkSanity

open Set unitInterval Topology
open scoped Manifold

attribute [local instance] StripBox.fact_neg_one_lt_one StripBox.fact_neg_one_le_one

section General

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Requirement (1) of the source: the points of the core of a framed link which lie over the
boundary of the surface are exactly the end points of its arcs. -/
theorem core_inter_boundary (L : BoundaryFramedLink 𝓢 S) :
    L.core ∩ {p | p.1 ∈ 𝓢.boundary S} =
      {x | ∃ k, ∃ t ∈ ({0, 1} : Set I), L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
        (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x} := by
  have hdisj := Set.disjoint_left.1 (𝓢.disjoint_interior_boundary (M := S))
  ext x
  constructor
  · rintro ⟨hx | hx, hb⟩
    · obtain ⟨k, θ, rfl⟩ := hx
      exact absurd hb (hdisj (L.isBoundaryFramed.2.1 k _))
    · obtain ⟨k, t, rfl⟩ := hx
      by_cases h0 : t = 0
      · exact ⟨k, t, Or.inl h0, rfl⟩
      by_cases h1 : t = 1
      · exact ⟨k, t, Or.inr h1, rfl⟩
      exact absurd hb (hdisj (L.isBoundaryFramed.2.2.1 k t _ (unitInterval.pos_iff_ne_zero.2 h0)
        (unitInterval.lt_one_iff_ne_one.2 h1)))
  · rintro ⟨k, t, ht, rfl⟩
    exact ⟨Or.inr ⟨k, t, rfl⟩, (L.isBoundaryFramed.2.2.2 k t ht).1 _⟩

/-- The core of a framed link is the middle line of its ribbon. -/
theorem core_subset_ribbon (L : BoundaryFramedLink 𝓢 S) : L.core ⊆ L.ribbon := by
  have hband : FramedLink.band (⟨1 / 2, by norm_num, by norm_num⟩ : I) =
      (⟨1 / 2, by norm_num, by norm_num⟩ : I) := Subtype.ext (by
    show (1 + 2 * (1 / 2 : ℝ)) / 4 = 1 / 2
    norm_num)
  rintro x (⟨k, θ, rfl⟩ | ⟨k, t, rfl⟩)
  · exact Or.inl ⟨k, θ, ⟨1 / 2, by norm_num, by norm_num⟩, by rw [hband]⟩
  · exact Or.inr ⟨k, t, ⟨1 / 2, by norm_num, by norm_num⟩, by rw [hband]⟩

/-- Every framed link is isotopic to itself. -/
theorem isotopic_refl (L : BoundaryFramedLink 𝓢 S) : L.Isotopic L := by
  refine ⟨ContinuousMap.id _, ContinuousMap.HomotopicWith.refl _ ⟨⟨Homeomorph.refl _, rfl⟩, ?_⟩,
    by simp, by simp⟩
  exact L.isBoundaryFramed

/-- An isotopy ends with a homeomorphism of the thickened surface which carries the ribbon and
the core of the first link onto those of the second. -/
theorem exists_homeomorph_of_isotopic {L L' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') :
    ∃ e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1),
      e '' L.ribbon = L'.ribbon ∧ e '' L.core = L'.core := by
  obtain ⟨φ, ⟨F⟩, hr, hc⟩ := h
  obtain ⟨⟨e, he⟩, -⟩ := F.prop' 1
  have heq : (e : S × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1) = φ := by
    rw [he]
    ext1 x
    exact F.map_one_left x
  exact ⟨e, by rw [heq]; exact hr, by rw [heq]; exact hc⟩

/-- Isotopic framed links are empty together. -/
theorem core_nonempty_iff_of_isotopic {L L' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') :
    L.core.Nonempty ↔ L'.core.Nonempty := by
  obtain ⟨φ, -, -, hc⟩ := h
  rw [← hc, Set.image_nonempty]

/-- All along an isotopy of a framed link, an end of an arc stays over its boundary
component. -/
theorem homotopy_end_mem_connectedComponentIn {L : BoundaryFramedLink 𝓢 S}
    {φ : C(S × Ioo (-1 : ℝ) 1, S × Ioo (-1 : ℝ) 1)}
    (F : (ContinuousMap.id _).HomotopyWith φ fun f =>
      (∃ e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1), ⇑e = ⇑f) ∧
        IsBoundaryFramed 𝓢 (fun k => f.comp (L.closed k)) fun k => f.comp (L.arc k))
    (k : L.κ) {t : I} (ht : t ∈ ({0, 1} : Set I)) (τ : I) :
    (F (τ, L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1 ∈ connectedComponentIn (𝓢.boundary S)
        (L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 := by
  set p := L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
    (⟨1 / 2, by norm_num, by norm_num⟩ : I)) with hp
  have hcont : Continuous fun r : I => (F (r, p)).1 :=
    continuous_fst.comp (F.continuous.comp (by fun_prop))
  have hsub : range (fun r : I => (F (r, p)).1) ⊆ 𝓢.boundary S := by
    rintro _ ⟨r, rfl⟩
    exact ((F.prop' r).2.2.2.2 k t ht).1 _
  have h0 : p.1 ∈ range fun r : I => (F (r, p)).1 := ⟨0, by
    show (F (0, p)).1 = p.1
    rw [F.apply_zero]
    rfl⟩
  exact (isPreconnected_range hcont).subset_connectedComponentIn h0 hsub ⟨τ, rfl⟩

/-- Requirements (1) and (3) of the source are kept all along an isotopy: the homeomorphism at
its end carries every end of an arc to a point over the same boundary component, and it keeps
the order of the elevations of the ends which lie over one boundary component. -/
theorem exists_homeomorph_ends_of_isotopic {L L' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') :
    ∃ e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1),
      e '' L.ribbon = L'.ribbon ∧ e '' L.core = L'.core ∧
      (∀ k, ∀ t ∈ ({0, 1} : Set I),
        (e (L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
          (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1 ∈ connectedComponentIn (𝓢.boundary S)
            (L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
              (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1) ∧
      ∀ k k', ∀ t ∈ ({0, 1} : Set I), ∀ t' ∈ ({0, 1} : Set I),
        (L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 ∈ connectedComponentIn (𝓢.boundary S)
            (L.arc k' (t', (⟨1 / 2, by norm_num, by norm_num⟩ : I),
              (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 →
        ((L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ) <
            (L.arc k' (t', (⟨1 / 2, by norm_num, by norm_num⟩ : I),
              (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 →
        ((e (L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
          (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).2 : ℝ) <
            (e (L.arc k' (t', (⟨1 / 2, by norm_num, by norm_num⟩ : I),
              (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).2 := by
  obtain ⟨φ, ⟨F⟩, hr, hc⟩ := h
  obtain ⟨⟨e, he⟩, -⟩ := F.prop' 1
  have heq : ∀ x, e x = F (1, x) := fun x => congrFun he x
  have hφ : (e : S × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1) = φ := by
    funext x
    rw [heq, F.apply_one]
  refine ⟨e, by rw [hφ]; exact hr, by rw [hφ]; exact hc, fun k t ht => ?_,
    fun k k' t ht t' ht' hmem hlt => ?_⟩
  · rw [heq]
    exact homotopy_end_mem_connectedComponentIn F k ht 1
  · rw [heq, heq]
    set p := L.arc k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)) with hp
    set q := L.arc k' (t', (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)) with hq
    -- the difference of the two elevations is continuous along the isotopy and never vanishes
    have hd : Continuous fun r : I => ((F (r, q)).2 : ℝ) - (F (r, p)).2 :=
      (continuous_subtype_val.comp (continuous_snd.comp (F.continuous.comp (by fun_prop)))).sub
        (continuous_subtype_val.comp (continuous_snd.comp (F.continuous.comp (by fun_prop))))
    have hkt : (k, t) ≠ (k', t') := by
      intro hkk
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkk
      exact lt_irrefl _ hlt
    have hne : ∀ r : I, ((F (r, q)).2 : ℝ) - (F (r, p)).2 ≠ 0 := by
      intro r h0
      have h1 := homotopy_end_mem_connectedComponentIn F k ht r
      have h2 := homotopy_end_mem_connectedComponentIn F k' ht' r
      have hcomp : (F (r, p)).1 ∈ connectedComponentIn (𝓢.boundary S) (F (r, q)).1 := by
        rw [← connectedComponentIn_eq h2, connectedComponentIn_eq hmem]
        exact h1
      exact ((F.prop' r).2.2.2.2 k t ht).2.2.2 k' t' ht' hkt hcomp
        (Subtype.ext (show ((F (r, p)).2 : ℝ) = (F (r, q)).2 by linarith))
    by_contra hcon
    have h0 : (0 : ℝ) ∈ Icc (((F (1, q)).2 : ℝ) - (F (1, p)).2)
        (((F (0, q)).2 : ℝ) - (F (0, p)).2) := by
      refine ⟨by linarith [not_lt.1 hcon], ?_⟩
      rw [F.apply_zero, F.apply_zero]
      exact (sub_pos.2 hlt).le
    obtain ⟨r, hr0⟩ := intermediate_value_univ (1 : I) 0 hd h0
    exact hne r hr0

/-- On a surface without boundary a framed link has no arcs, and every injective map
moves it to a framed link. -/
theorem isBoundaryFramed_comp_of_boundary_eq_empty (hS : 𝓢.boundary S = ∅)
    (L : BoundaryFramedLink 𝓢 S) (f : C(S × Ioo (-1 : ℝ) 1, S × Ioo (-1 : ℝ) 1))
    (hf : Function.Injective f) :
    IsBoundaryFramed 𝓢 (fun k => f.comp (L.closed k)) fun k => f.comp (L.arc k) := by
  have hκ : ∀ _ : L.κ, False := fun k => by
    have h := (L.isBoundaryFramed.2.2.2 k 0 (Or.inl rfl)).1 (0, 0)
    rw [hS] at h
    exact h
  have hint : ∀ p : S, p ∈ 𝓢.interior S := fun p => by
    rw [← ModelWithCorners.compl_boundary, hS, compl_empty]
    exact mem_univ p
  refine ⟨?_, fun k x => hint _, fun k => (hκ k).elim, fun k => (hκ k).elim⟩
  rintro (⟨k, x⟩ | ⟨k, x⟩) (⟨k', x'⟩ | ⟨k', x'⟩) h
  · exact L.isBoundaryFramed.1 (a₁ := Sum.inl (k, x)) (a₂ := Sum.inl (k', x')) (hf h)
  · exact (hκ k').elim
  · exact (hκ k).elim
  · exact (hκ k).elim

/-- On a surface without boundary, where the framed links are the closed ones, isotopy is
symmetric: the isotopy is run backwards after the inverse of its last homeomorphism.  Over a
surface with boundary the three requirements are asked of the thickened bands of the first link
all along the isotopy; carrying the bands of the second link along the reversed isotopy needs
that a homeomorphism of the thickened surface keeps its boundary, and that case is
`isotopic_symm_of_forall_homeomorph` below. -/
theorem isotopic_symm_of_boundary_eq_empty (hS : 𝓢.boundary S = ∅)
    {L L' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') : L'.Isotopic L := by
  obtain ⟨φ, ⟨F⟩, hr, hc⟩ := h
  obtain ⟨⟨e, he⟩, -⟩ := F.prop' 1
  have heq : ∀ x, e x = φ x := fun x => (congrFun he x).trans (F.apply_one x)
  have hφ : (φ : S × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1) = e := funext fun x => (heq x).symm
  refine ⟨⟨e.symm, e.symm.continuous⟩, ⟨?_⟩, ?_, ?_⟩
  · refine
      { toFun := fun q => F (σ q.1, e.symm q.2)
        continuous_toFun := F.continuous.comp (by fun_prop)
        map_zero_left := fun x => ?_
        map_one_left := fun x => ?_
        prop' := fun τ => ?_ }
    · show F (σ 0, e.symm x) = x
      rw [unitInterval.symm_zero, F.apply_one, ← heq, e.apply_symm_apply]
    · show F (σ 1, e.symm x) = e.symm x
      rw [unitInterval.symm_one, F.apply_zero]
      rfl
    · obtain ⟨⟨eτ, heτ⟩, -⟩ := F.prop' (σ τ)
      have hτ : ∀ x, (e.symm.trans eτ) x = F (σ τ, e.symm x) := fun x => congrFun heτ (e.symm x)
      refine ⟨⟨e.symm.trans eτ, funext hτ⟩,
        isBoundaryFramed_comp_of_boundary_eq_empty hS L' _ fun x y hxy => ?_⟩
      exact (e.symm.trans eτ).injective ((hτ x).trans (hxy.trans (hτ y).symm))
  · show e.symm '' L'.ribbon = L.ribbon
    rw [← hr, hφ, image_image]
    simp
  · show e.symm '' L'.core = L.core
    rw [← hc, hφ, image_image]
    simp

/-- On a surface without boundary, isotopy of framed links is transitive: the two isotopies are
run one after the other.  For surfaces with boundary see `isotopic_trans_of_forall_homeomorph`
below. -/
theorem isotopic_trans_of_boundary_eq_empty (hS : 𝓢.boundary S = ∅)
    {L L' L'' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') (h' : L'.Isotopic L'') :
    L.Isotopic L'' := by
  obtain ⟨φ, ⟨F⟩, hr, hc⟩ := h
  obtain ⟨ψ, ⟨G⟩, hr', hc'⟩ := h'
  refine ⟨ψ.comp φ, ⟨?_⟩, ?_, ?_⟩
  · -- the second isotopy, after the last map of the first
    let G' : ContinuousMap.Homotopy φ (ψ.comp φ) :=
      { toFun := fun q => G (q.1, φ q.2)
        continuous_toFun := G.continuous.comp (by fun_prop)
        map_zero_left := fun x => by
          show G (0, φ x) = φ x
          rw [G.apply_zero]
          rfl
        map_one_left := fun x => by
          show G (1, φ x) = ψ (φ x)
          rw [G.apply_one] }
    refine { toHomotopy := F.toHomotopy.trans G', prop' := fun τ => ?_ }
    have hhom : ∃ e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1),
        ∀ x, e x = (F.toHomotopy.trans G') (τ, x) := by
      by_cases hτ : (τ : ℝ) ≤ 1 / 2
      · obtain ⟨⟨e, he⟩, -⟩ := F.prop'
          ⟨2 * τ, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨τ.2.1, hτ⟩⟩
        refine ⟨e, fun x => ?_⟩
        rw [ContinuousMap.Homotopy.trans_apply, dif_pos hτ]
        exact congrFun he x
      · obtain ⟨⟨e₁, he₁⟩, -⟩ := F.prop' 1
        obtain ⟨⟨e₂, he₂⟩, -⟩ := G.prop'
          ⟨2 * τ - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hτ).le, τ.2.2⟩⟩
        refine ⟨e₁.trans e₂, fun x => ?_⟩
        rw [ContinuousMap.Homotopy.trans_apply, dif_neg hτ]
        have h1 : e₁ x = φ x := (congrFun he₁ x).trans (F.apply_one x)
        show e₂ (e₁ x) = G (_, φ x)
        rw [h1]
        exact congrFun he₂ (φ x)
    obtain ⟨e, he⟩ := hhom
    exact ⟨⟨e, funext he⟩, isBoundaryFramed_comp_of_boundary_eq_empty hS L _ fun x y hxy =>
      e.injective ((he x).trans (hxy.trans (he y).symm))⟩
  · rw [ContinuousMap.coe_comp, image_comp, hr, hr']
  · rw [ContinuousMap.coe_comp, image_comp, hc, hc']

/-- The empty framed link. -/
def emptyLink : BoundaryFramedLink 𝓢 S where
  ι := Empty
  κ := Empty
  closed k := k.elim
  arc k := k.elim
  isBoundaryFramed := by
    refine ⟨?_, fun k => k.elim, fun k => k.elim, fun k => k.elim⟩
    rintro (⟨k, -⟩ | ⟨k, -⟩)
    · exact k.elim
    · exact k.elim

theorem core_emptyLink : (emptyLink : BoundaryFramedLink 𝓢 S).core = ∅ := by
  ext x
  simp only [BoundaryFramedLink.core, mem_union, mem_empty_iff_false, iff_false]
  rintro (⟨k, -⟩ | ⟨k, -⟩)
  · exact Empty.elim k
  · exact Empty.elim k

end General

section Strip

/-- Straight bands across the strip `[-1, 1] × ℝ` at pairwise different elevations form a framed
link: they are disjoint, end on the two boundary lines with a vertical framing pointing upwards,
and the ends on each boundary line have different heights. -/
theorem isBoundaryFramed_boxes {κ : Type} (y : κ → ℝ) (b : κ → Bool)
    (hb : Function.Injective b) :
    IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ) (fun k : Empty => k.elim)
      (fun k => StripBox.box (y k) (b k)) := by
  refine ⟨StripBox.injective_sumElim_of_isEmpty _
      (StripBox.box_injective y b fun k k' hk => Or.inl fun e => hk (hb e)),
    fun k => k.elim, fun k t x h0 h1 => StripBox.box_mem_interior _ _ x h0 h1, fun k t ht =>
    ⟨fun x => StripBox.box_mem_boundary _ _ ht x, fun s => rfl,
      fun s s' hs => StripBox.box_snd_lt _ _ _ _ hs, fun k' t' ht' hne hmem hh => ?_⟩⟩
  have hk : k = k' := by
    apply hb
    have h1 := congrArg (fun r : Ioo (-1 : ℝ) 1 => (r : ℝ)) hh
    simp only [StripBox.box_snd_core] at h1
    by_contra hbb
    have h2 := StripBox.abs_elev_sub_of_ne hbb
    rw [h1, sub_self, abs_zero] at h2
    norm_num at h2
  subst hk
  have hfst := (StripBox.mem_connectedComponentIn_boundary_iff
    (StripBox.box_mem_boundary _ _ ht' _)).1 hmem
  have h3 : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg (fun r : Icc (-1 : ℝ) 1 => (r : ℝ)) hfst
  exact hne (Prod.ext rfl (Subtype.ext (by linarith)))

/-- The two straight bands over the segment `y = c`, at the elevations `0` and `1/2`, form a
framed link. -/
theorem isBoundaryFramed_stripArcs (c : ℝ) :
    IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ) (fun k : Empty => k.elim)
      (fun k : Bool => StripBox.box c k) :=
  isBoundaryFramed_boxes (fun _ => c) id Function.injective_id

/-- The example of the source: two arcs across the strip `[-1, 1] × ℝ`, over the segment
`y = c`, at the elevations `0` and `1/2`. -/
def stripArcs (c : ℝ) : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ) where
  ι := Empty
  κ := Bool
  closed k := k.elim
  arc k := StripBox.box c k
  isBoundaryFramed := isBoundaryFramed_stripArcs c

/-- One arc across the strip, over the segment `y = c`, at the elevation `0`. -/
def stripArc (c : ℝ) : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ) where
  ι := Empty
  κ := Unit
  closed k := k.elim
  arc _ := StripBox.box c false
  isBoundaryFramed := isBoundaryFramed_boxes (fun _ => c) (fun _ => false) fun _ _ _ => rfl

theorem mem_ribbon_stripArcs (c : ℝ) (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    p ∈ (stripArcs c).ribbon ↔ ∃ (k : Bool) (t s : I), StripBox.box c k
      (t, FramedLink.band s, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = p := by
  constructor
  · rintro (⟨k, -⟩ | ⟨k, t, s, rfl⟩)
    · exact Empty.elim k
    · exact ⟨k, t, s, rfl⟩
  · rintro ⟨k, t, s, rfl⟩
    exact Or.inr ⟨k, t, s, rfl⟩

theorem mem_core_stripArcs (c : ℝ) (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    p ∈ (stripArcs c).core ↔ ∃ (k : Bool) (t : I), StripBox.box c k
      (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) =
        p := by
  constructor
  · rintro (⟨k, -⟩ | ⟨k, t, rfl⟩)
    · exact Empty.elim k
    · exact ⟨k, t, rfl⟩
  · rintro ⟨k, t, rfl⟩
    exact Or.inr ⟨k, t, rfl⟩

/-- The core of the two arcs: the two segments over `y = c` at the elevations `0` and `1/2`. -/
theorem core_stripArcs (c : ℝ) :
    (stripArcs c).core = {p | p.1.2 = c ∧ ((p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 / 2)} := by
  ext p
  rw [mem_core_stripArcs]
  constructor
  · rintro ⟨k, t, rfl⟩
    refine ⟨StripBox.box_fst_snd_core c k t _, ?_⟩
    have h := StripBox.box_snd_core c k t (⟨1 / 2, by norm_num, by norm_num⟩ : I)
    cases k
    · exact Or.inl h
    · exact Or.inr h
  · rintro ⟨h1, h2⟩
    have hx := p.1.1.2
    refine ⟨decide ((p.2 : ℝ) = 1 / 2), ⟨((p.1.1 : ℝ) + 1) / 2, by
      constructor <;> linarith [hx.1, hx.2]⟩, ?_⟩
    refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) (Subtype.ext ?_)
    · show 2 * (((p.1.1 : ℝ) + 1) / 2) - 1 = p.1.1
      ring
    · rw [h1]
      exact StripBox.box_fst_snd_core c _ _ _
    · rw [StripBox.box_snd_core]
      rcases h2 with h2 | h2
      · rw [h2]
        simp [StripBox.elev]
      · rw [h2]
        simp [StripBox.elev]

/-- Two arcs across the strip at the same elevation are not a framed link: their ends on a
boundary line have the same height, against requirement (3) of the source. -/
theorem not_isBoundaryFramed_level :
    ¬ IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ) (fun k : Empty => k.elim)
      (fun k : Bool => StripBox.box (if k then 1 else 0) false) := by
  intro h
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := Or.inl rfl
  refine (h.2.2.2 false 0 h0).2.2.2 true 0 h0 (by simp) ?_ ?_
  · exact (StripBox.mem_connectedComponentIn_boundary_iff
      (StripBox.box_mem_boundary _ _ h0 _)).2 rfl
  · exact Subtype.ext (by rw [StripBox.box_snd_core, StripBox.box_snd_core])

/-- The source's example as a framed link: for every `c` there is a boundary framed link without
closed components whose arcs are the two straight bands over the segment `y = c`, at the
elevations `0` and `1/2`, with the framing pointing upwards. -/
theorem exists_boundaryFramedLink_stripArcs (c : ℝ) :
    ∃ L : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ),
      ∃ e : L.κ ≃ Bool, ∀ k, L.arc k = StripBox.box c (e k) :=
  ⟨stripArcs c, Equiv.refl _, fun _ => rfl⟩

/-- No boundary framed link has for its arcs two straight bands across the strip at the same
elevation: their ends on a boundary line would have the same height, against requirement (3) of
the source. -/
theorem not_exists_boundaryFramedLink_level :
    ¬ ∃ L : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ),
      ∃ e : L.κ ≃ Bool, ∀ k, L.arc k = StripBox.box (if e k then 1 else 0) false := by
  rintro ⟨L, e, hL⟩
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := Or.inl rfl
  refine (L.isBoundaryFramed.2.2.2 (e.symm false) 0 h0).2.2.2 (e.symm true) 0 h0 ?_ ?_ ?_
  · intro h
    have h1 := congrArg (fun p : L.κ × I => e p.1) h
    simp at h1
  · rw [hL, hL]
    exact (StripBox.mem_connectedComponentIn_boundary_iff
      (StripBox.box_mem_boundary _ _ h0 _)).2 rfl
  · rw [hL, hL]
    exact Subtype.ext (by rw [StripBox.box_snd_core, StripBox.box_snd_core])

/-- A band across the strip which is tilted along the boundary lines is not a framed link: at
its ends the framing is not parallel to the interval factor, against requirement (2) of the
source.  The band is embedded, meets the boundary in its two ends, and its heights grow across
the band. -/
theorem not_isBoundaryFramed_tiltBox :
    ¬ IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ) (fun k : Empty => k.elim)
      (fun _ : Unit => StripBox.tiltBox) := by
  intro h
  exact StripBox.tiltBox_fst_ne 0 ((h.2.2.2 () 0 (Or.inl rfl)).2.1 0)

/-- A vertical band across the strip whose framing points downwards is not a framed link: at
its ends the framing is parallel to the interval factor but directed toward `-1`, against
requirement (2) of the source. -/
theorem not_isBoundaryFramed_downBox :
    ¬ IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ) (fun k : Empty => k.elim)
      (fun _ : Unit => StripBox.downBox) := by
  intro h
  exact lt_asymm ((h.2.2.2 () 0 (Or.inl rfl)).2.2.1 0 1 zero_lt_one)
    (StripBox.downBox_snd_lt 0 _ zero_lt_one)

/-- No boundary framed link has the tilted band among its arcs, whatever its other components:
requirement (2) of the source, the framing at the ends is parallel to the interval factor. -/
theorem not_exists_boundaryFramedLink_tiltBox :
    ¬ ∃ L : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ),
      ∃ k, L.arc k = StripBox.tiltBox := by
  rintro ⟨L, k, hk⟩
  have h := (L.isBoundaryFramed.2.2.2 k 0 (Or.inl rfl)).2.1 0
  rw [hk] at h
  exact StripBox.tiltBox_fst_ne 0 h

/-- No boundary framed link has the band framed downwards among its arcs, whatever its other
components: requirement (2) of the source, the framing at the ends is directed toward `1`. -/
theorem not_exists_boundaryFramedLink_downBox :
    ¬ ∃ L : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ),
      ∃ k, L.arc k = StripBox.downBox := by
  rintro ⟨L, k, hk⟩
  have h := (L.isBoundaryFramed.2.2.2 k 0 (Or.inl rfl)).2.2.1 0 1 zero_lt_one
  rw [hk] at h
  exact lt_asymm h (StripBox.downBox_snd_lt 0 _ zero_lt_one)

/-- Sliding the two arcs along the strip is an isotopy of framed links. -/
theorem isotopic_stripArcs (c : ℝ) : (stripArcs 0).Isotopic (stripArcs c) := by
  refine ⟨⟨StripBox.shift c, (StripBox.shift c).continuous⟩, ⟨?_⟩, ?_, ?_⟩
  · refine
      { toContinuousMap := StripBox.shiftPath c
        map_zero_left := fun p => ?_
        map_one_left := fun p => ?_
        prop' := fun t => ⟨⟨StripBox.shift (t * c), rfl⟩, ?_⟩ }
    · show StripBox.shiftPath c (0, p) = p
      rw [StripBox.shiftPath_apply, StripBox.shift_apply]
      simp
    · show StripBox.shiftPath c (1, p) = StripBox.shift c p
      rw [StripBox.shiftPath_apply]
      simp
    · have h := isBoundaryFramed_stripArcs (0 + (t : ℝ) * c)
      have ha : (fun k : Bool => StripBox.box (0 + (t : ℝ) * c) k) = fun k : Bool =>
          (⟨StripBox.shift (t * c), (StripBox.shift (t * c)).continuous⟩ :
            C((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1)).comp
          (StripBox.box 0 k) :=
        funext fun k => ContinuousMap.ext fun p => (StripBox.shift_box _ _ _ _).symm
      have hc : (fun k : Empty => (k.elim : C(Circle × I × I,
          (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1))) = fun k : Empty =>
          (⟨StripBox.shift (t * c), (StripBox.shift (t * c)).continuous⟩ :
            C((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1)).comp
          k.elim :=
        funext fun k => k.elim
      rw [ha, hc] at h
      exact h
  · ext p
    rw [mem_ribbon_stripArcs]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, t, s, rfl⟩ := (mem_ribbon_stripArcs 0 q).1 hq
      exact ⟨k, t, s, ((StripBox.shift_box c 0 k _).trans (by rw [zero_add])).symm⟩
    · rintro ⟨k, t, s, rfl⟩
      exact ⟨_, (mem_ribbon_stripArcs 0 _).2 ⟨k, t, s, rfl⟩,
        (StripBox.shift_box c 0 k _).trans (by rw [zero_add])⟩
  · ext p
    rw [mem_core_stripArcs]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, t, rfl⟩ := (mem_core_stripArcs 0 q).1 hq
      exact ⟨k, t, ((StripBox.shift_box c 0 k _).trans (by rw [zero_add])).symm⟩
    · rintro ⟨k, t, rfl⟩
      exact ⟨_, (mem_core_stripArcs 0 _).2 ⟨k, t, rfl⟩,
        (StripBox.shift_box c 0 k _).trans (by rw [zero_add])⟩

/-- On the strip, a surface with boundary, the slides go both ways and compose: the pairs of arcs
over any two segments `y = a` and `y = b` are isotopic. -/
theorem isotopic_stripArcs_stripArcs (a b : ℝ) : (stripArcs a).Isotopic (stripArcs b) := by
  have hab : a + (b - a) = b := by ring
  refine ⟨⟨StripBox.shift (b - a), (StripBox.shift (b - a)).continuous⟩, ⟨?_⟩, ?_, ?_⟩
  · refine
      { toContinuousMap := StripBox.shiftPath (b - a)
        map_zero_left := fun p => ?_
        map_one_left := fun p => ?_
        prop' := fun t => ⟨⟨StripBox.shift (t * (b - a)), rfl⟩, ?_⟩ }
    · show StripBox.shiftPath (b - a) (0, p) = p
      rw [StripBox.shiftPath_apply, StripBox.shift_apply]
      simp
    · show StripBox.shiftPath (b - a) (1, p) = StripBox.shift (b - a) p
      rw [StripBox.shiftPath_apply]
      simp
    · have h := isBoundaryFramed_stripArcs (a + (t : ℝ) * (b - a))
      have ha : (fun k : Bool => StripBox.box (a + (t : ℝ) * (b - a)) k) = fun k : Bool =>
          (⟨StripBox.shift (t * (b - a)), (StripBox.shift (t * (b - a))).continuous⟩ :
            C((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1)).comp
          (StripBox.box a k) :=
        funext fun k => ContinuousMap.ext fun p => (StripBox.shift_box _ _ _ _).symm
      have hc : (fun k : Empty => (k.elim : C(Circle × I × I,
          (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1))) = fun k : Empty =>
          (⟨StripBox.shift (t * (b - a)), (StripBox.shift (t * (b - a))).continuous⟩ :
            C((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1, (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1)).comp
          k.elim :=
        funext fun k => k.elim
      rw [ha, hc] at h
      exact h
  · ext p
    rw [mem_ribbon_stripArcs]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, t, s, rfl⟩ := (mem_ribbon_stripArcs a q).1 hq
      exact ⟨k, t, s, ((StripBox.shift_box (b - a) a k _).trans (by rw [hab])).symm⟩
    · rintro ⟨k, t, s, rfl⟩
      exact ⟨_, (mem_ribbon_stripArcs a _).2 ⟨k, t, s, rfl⟩,
        (StripBox.shift_box (b - a) a k _).trans (by rw [hab])⟩
  · ext p
    rw [mem_core_stripArcs]
    constructor
    · rintro ⟨q, hq, rfl⟩
      obtain ⟨k, t, rfl⟩ := (mem_core_stripArcs a q).1 hq
      exact ⟨k, t, ((StripBox.shift_box (b - a) a k _).trans (by rw [hab])).symm⟩
    · rintro ⟨k, t, rfl⟩
      exact ⟨_, (mem_core_stripArcs a _).2 ⟨k, t, rfl⟩,
        (StripBox.shift_box (b - a) a k _).trans (by rw [hab])⟩

/-- The two arcs are not isotopic to the empty link. -/
theorem not_isotopic_emptyLink_stripArcs (c : ℝ) : ¬ (stripArcs c).Isotopic emptyLink := by
  intro h
  have h1 := (core_nonempty_iff_of_isotopic h).1
    ⟨_, (mem_core_stripArcs c _).2 ⟨false, 0, rfl⟩⟩
  rw [core_emptyLink] at h1
  exact Set.not_nonempty_empty h1

/-- No continuous map carries the core of one arc across the strip onto the core of two arcs:
the first is connected, the second is not. -/
theorem image_core_stripArc_ne (c c' : ℝ) (φ : C((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1,
    (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1)) : φ '' (stripArc c).core ≠ (stripArcs c').core := by
  intro hc
  have hcore : (stripArc c).core = range fun t : I => StripBox.box c false
      (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) := by
    ext p
    constructor
    · rintro (⟨k, -⟩ | ⟨k, t, rfl⟩)
      · exact Empty.elim k
      · exact ⟨t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact Or.inr ⟨(), t, rfl⟩
  have hpre : IsPreconnected ((fun p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) ''
      (stripArcs c').core) := by
    rw [← hc, hcore]
    refine ((isPreconnected_range ?_).image _ φ.continuous.continuousOn).image _
      (by fun_prop : Continuous fun p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 =>
        (p.2 : ℝ)).continuousOn
    exact (StripBox.box c false).continuous.comp (by fun_prop)
  have h0 : (0 : ℝ) ∈ (fun p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) ''
      (stripArcs c').core :=
    ⟨_, (mem_core_stripArcs c' _).2 ⟨false, 0, rfl⟩, StripBox.box_snd_core c' false 0 _⟩
  have h1 : (1 / 2 : ℝ) ∈ (fun p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 => (p.2 : ℝ)) ''
      (stripArcs c').core :=
    ⟨_, (mem_core_stripArcs c' _).2 ⟨true, 0, rfl⟩, StripBox.box_snd_core c' true 0 _⟩
  obtain ⟨p, hp, hp4⟩ := hpre.Icc_subset h0 h1
    (⟨by norm_num, by norm_num⟩ : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2))
  have hp4' : (p.2 : ℝ) = 1 / 4 := hp4
  rw [core_stripArcs] at hp
  rcases hp.2 with h | h <;> rw [hp4'] at h <;> norm_num at h

/-- One arc across the strip is not isotopic to two arcs. -/
theorem not_isotopic_stripArc_stripArcs (c c' : ℝ) :
    ¬ (stripArc c).Isotopic (stripArcs c') := by
  rintro ⟨φ, -, -, hc⟩
  exact image_core_stripArc_ne c c' φ hc

/-- Two arcs across the strip are not isotopic to one arc: the inverse of the last homeomorphism
of an isotopy would carry the core of the one arc onto the core of the two. -/
theorem not_isotopic_stripArcs_stripArc (c c' : ℝ) :
    ¬ (stripArcs c).Isotopic (stripArc c') := by
  intro h
  obtain ⟨e, -, hc⟩ := exists_homeomorph_of_isotopic h
  refine image_core_stripArc_ne c' c ⟨e.symm, e.symm.continuous⟩ ?_
  show e.symm '' (stripArc c').core = (stripArcs c).core
  rw [← hc, image_image]
  simp

/-- Two straight arcs across the strip and a closed band below them form a framed link: the
closed band lies over the interior of the strip and is disjoint from the two arcs. -/
theorem isBoundaryFramed_stripArcs_ring (c : ℝ) :
    IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ)
      (fun _ : Unit => StripBox.ring) (fun k : Bool => StripBox.box c k) := by
  have h := isBoundaryFramed_stripArcs c
  refine ⟨?_, fun k x => StripBox.ring_mem_interior x, h.2.2.1, h.2.2.2⟩
  rintro (⟨k, x⟩ | ⟨k, x⟩) (⟨k', x'⟩ | ⟨k', x'⟩) hxy
  · exact congrArg Sum.inl (Prod.ext rfl (StripBox.ring_injective hxy))
  · exact absurd (congrArg (fun r : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 => (r.2 : ℝ)) hxy)
      (StripBox.ring_snd_lt_box_snd x c k' x').ne
  · exact absurd (congrArg (fun r : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1 => (r.2 : ℝ)) hxy)
      (StripBox.ring_snd_lt_box_snd x' c k x).ne'
  · exact congrArg Sum.inr
      (Sum.inr.inj (h.1 (a₁ := Sum.inr (k, x)) (a₂ := Sum.inr (k', x')) hxy))

/-- A framed link with both kinds of components: the two arcs across the strip over the segment
`y = c`, and a closed component around the origin at the elevation `-1/2`. -/
def stripArcsRing (c : ℝ) : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ) where
  ι := Unit
  κ := Bool
  closed _ := StripBox.ring
  arc k := StripBox.box c k
  isBoundaryFramed := isBoundaryFramed_stripArcs_ring c

/-- The closed component adds no end: the points of the core over the boundary of the strip are
the four ends of the two arcs, as for the two arcs alone. -/
theorem core_stripArcsRing_inter_boundary (c : ℝ) :
    (stripArcsRing c).core ∩ {p | p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)} =
      (stripArcs c).core ∩
        {p | p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ)} := by
  rw [core_inter_boundary, core_inter_boundary]
  rfl

/-- The core of the closed component: the circle of radius `3/8` around the origin, at the
elevation `-1/2`, which the two arcs do not meet. -/
theorem core_stripArcsRing_diff (c : ℝ) :
    (stripArcsRing c).core \ (stripArcs c).core =
      {p | (p.1.1 : ℝ) ^ 2 + p.1.2 ^ 2 = (3 / 8) ^ 2 ∧ (p.2 : ℝ) = -1 / 2} := by
  ext p
  constructor
  · rintro ⟨⟨k, θ, rfl⟩ | ⟨k, t, rfl⟩, hp⟩
    · refine ⟨?_, ?_⟩
      · show ((1 + (1 / 2 : ℝ)) / 4 * (θ : ℂ).re) ^ 2 + ((1 + (1 / 2 : ℝ)) / 4 * (θ : ℂ).im) ^ 2 =
          (3 / 8) ^ 2
        have h := LinkBasicExample.circle_re_sq_add_im_sq θ
        nlinarith [h]
      · show -1 / 2 + ((1 / 2 : ℝ) - 1 / 2) / 4 = -1 / 2
        ring
    · exact absurd ((mem_core_stripArcs c _).2 ⟨k, t, rfl⟩) hp
  · rintro ⟨h1, h2⟩
    have hn : ‖(⟨(8 / 3 : ℝ) * (p.1.1 : ℝ), (8 / 3 : ℝ) * p.1.2⟩ : ℂ)‖ = 1 :=
      LinkBasicExample.norm_eq_one_of_re_sq_add_im_sq (by
        show ((8 / 3 : ℝ) * (p.1.1 : ℝ)) ^ 2 + ((8 / 3 : ℝ) * p.1.2) ^ 2 = 1
        nlinarith [h1])
    refine ⟨Or.inl ⟨(), ⟨⟨(8 / 3 : ℝ) * (p.1.1 : ℝ), (8 / 3 : ℝ) * p.1.2⟩,
      mem_sphere_zero_iff_norm.2 hn⟩, ?_⟩, fun hp => ?_⟩
    · refine Prod.ext (Prod.ext (Subtype.ext ?_) ?_) (Subtype.ext ?_)
      · show (1 + (1 / 2 : ℝ)) / 4 * ((8 / 3 : ℝ) * (p.1.1 : ℝ)) = p.1.1
        ring
      · show (1 + (1 / 2 : ℝ)) / 4 * ((8 / 3 : ℝ) * p.1.2) = p.1.2
        ring
      · show -1 / 2 + ((1 / 2 : ℝ) - 1 / 2) / 4 = p.2
        rw [h2]
        ring
    · rw [core_stripArcs] at hp
      rcases hp.2 with h | h <;> rw [h2] at h <;> norm_num at h

/-- The two crossed bands across the strip form a framed link: they are disjoint, end on the two
boundary lines with a vertical framing pointing upwards, and on each boundary line their two
ends have the heights `0` and `1/2`. -/
theorem isBoundaryFramed_crossedArcs :
    IsBoundaryFramed ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (S := Icc (-1 : ℝ) 1 × ℝ) (fun k : Empty => k.elim)
      (fun k : Bool => StripBox.crossBox k) := by
  refine ⟨StripBox.injective_sumElim_of_isEmpty _ StripBox.crossBox_injective,
    fun k => k.elim, fun k t x h0 h1 => StripBox.crossBox_mem_interior _ x h0 h1, fun k t ht =>
    ⟨fun x => StripBox.crossBox_mem_boundary _ ht x, fun s => rfl,
      fun s s' hs => StripBox.crossBox_snd_lt _ _ _ hs, fun k' t' ht' hne hmem hh => ?_⟩⟩
  have hfst := (StripBox.mem_connectedComponentIn_boundary_iff
    (StripBox.crossBox_mem_boundary _ ht' _)).1 hmem
  have h3 : 2 * (t : ℝ) - 1 = 2 * (t' : ℝ) - 1 := congrArg (fun r : Icc (-1 : ℝ) 1 => (r : ℝ)) hfst
  have htt : t = t' := Subtype.ext (by linarith)
  subst htt
  have h1 := congrArg (fun r : Ioo (-1 : ℝ) 1 => (r : ℝ)) hh
  simp only [StripBox.crossBox_snd_core] at h1
  have hk : k = k' := by
    by_contra hkk
    rcases ht with rfl | rfl
    · simp only [Set.Icc.coe_zero, StripBox.crossElev_zero] at h1
      have h2 := StripBox.abs_elev_sub_of_ne hkk
      rw [h1, sub_self, abs_zero] at h2
      norm_num at h2
    · simp only [Set.Icc.coe_one, StripBox.crossElev_one] at h1
      have h2 := StripBox.abs_elev_sub_of_ne (b := !k) (b' := !k') (by simpa using hkk)
      rw [h1, sub_self, abs_zero] at h2
      norm_num at h2
  exact hne (Prod.ext hk rfl)

/-- Two arcs across the strip which cross over: the first runs over the segment `y = 0` and
climbs from the elevation `0` to `1/2`, the second runs over the segment `y = 1` and descends
from `1/2` to `0`.  On the left boundary line the first arc ends below the second, on the right
boundary line above it. -/
def crossedArcs : BoundaryFramedLink ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (-1 : ℝ) 1 × ℝ) where
  ι := Empty
  κ := Bool
  closed k := k.elim
  arc k := StripBox.crossBox k
  isBoundaryFramed := isBoundaryFramed_crossedArcs

theorem mem_core_crossedArcs (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    p ∈ crossedArcs.core ↔ ∃ (k : Bool) (t : I), StripBox.crossBox k
      (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)) =
        p := by
  constructor
  · rintro (⟨k, -⟩ | ⟨k, t, rfl⟩)
    · exact Empty.elim k
    · exact ⟨k, t, rfl⟩
  · rintro ⟨k, t, rfl⟩
    exact Or.inr ⟨k, t, rfl⟩

/-- The core of the crossed arcs lies over the two segments `y = 0` and `y = 1`. -/
theorem snd_fst_of_mem_core_crossedArcs {p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1}
    (hp : p ∈ crossedArcs.core) : p.1.2 = 0 ∨ p.1.2 = 1 := by
  obtain ⟨k, t, rfl⟩ := (mem_core_crossedArcs p).1 hp
  rw [StripBox.crossBox_fst_snd_core]
  cases k
  · exact Or.inl rfl
  · exact Or.inr StripBox.crossPos_true

/-- The ends of the crossed arcs on the left boundary line: over `y = 0` at the elevation `0`,
and over `y = 1` at the elevation `1/2`. -/
theorem left_of_mem_core_crossedArcs {p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1}
    (hp : p ∈ crossedArcs.core) (hx : (p.1.1 : ℝ) = -1) :
    (p.1.2 = 0 ∧ (p.2 : ℝ) = 0) ∨ (p.1.2 = 1 ∧ (p.2 : ℝ) = 1 / 2) := by
  obtain ⟨k, t, rfl⟩ := (mem_core_crossedArcs p).1 hp
  have ht : (t : ℝ) = 0 := by
    rw [StripBox.crossBox_fst_fst] at hx
    linarith
  rw [StripBox.crossBox_fst_snd_core, StripBox.crossBox_snd_core, ht, StripBox.crossElev_zero]
  cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨StripBox.crossPos_true, rfl⟩

/-- The ends of the crossed arcs on the right boundary line: over `y = 0` at the elevation
`1/2`, and over `y = 1` at the elevation `0`. -/
theorem right_of_mem_core_crossedArcs {p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1}
    (hp : p ∈ crossedArcs.core) (hx : (p.1.1 : ℝ) = 1) :
    (p.1.2 = 0 ∧ (p.2 : ℝ) = 1 / 2) ∨ (p.1.2 = 1 ∧ (p.2 : ℝ) = 0) := by
  obtain ⟨k, t, rfl⟩ := (mem_core_crossedArcs p).1 hp
  have ht : (t : ℝ) = 1 := by
    rw [StripBox.crossBox_fst_fst] at hx
    linarith
  rw [StripBox.crossBox_fst_snd_core, StripBox.crossBox_snd_core, ht, StripBox.crossElev_one]
  cases k
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨StripBox.crossPos_true, rfl⟩

/-- Two parallel arcs are not isotopic to two arcs which cross over, whichever way the arcs
correspond: an isotopy keeps each end on its boundary line and keeps the order of the elevations
of the ends on each line, so its last homeomorphism would carry the lower arc onto a connected
set joining the left end of one crossed arc to the right end of the other.  The two links have
the same number of arcs, and on each boundary line their ends have the same two elevations. -/
theorem not_isotopic_stripArcs_crossedArcs (c : ℝ) : ¬ (stripArcs c).Isotopic crossedArcs := by
  intro h
  obtain ⟨e, -, hc, hcomp, hord⟩ := exists_homeomorph_ends_of_isotopic h
  have h0 : (0 : I) ∈ ({0, 1} : Set I) := Or.inl rfl
  have h1 : (1 : I) ∈ ({0, 1} : Set I) := Or.inr rfl
  have hcore : ∀ (k : Bool) (t : I), e (StripBox.box c k (t,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))) ∈
        crossedArcs.core := fun k t => by
    rw [← hc]
    exact mem_image_of_mem _ ((mem_core_stripArcs c _).2 ⟨k, t, rfl⟩)
  -- the ends stay on their boundary lines
  have hx : ∀ (k : Bool), ∀ t ∈ ({0, 1} : Set I), ((e (StripBox.box c k (t,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1.1 : ℝ) =
        2 * (t : ℝ) - 1 := fun k t ht => by
    have h2 : (e (StripBox.box c k (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
        (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1.1 = (StripBox.box c k (t,
          (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1.1 :=
      (StripBox.mem_connectedComponentIn_boundary_iff
        (StripBox.box_mem_boundary c k ht _)).1 (hcomp k t ht)
    rw [h2]
    rfl
  -- on each boundary line the lower arc ends below the upper arc, before and after
  have hsame : ∀ t ∈ ({0, 1} : Set I), (StripBox.box c false (t,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 ∈
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ))
        (StripBox.box c true (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
          (⟨1 / 2, by norm_num, by norm_num⟩ : I))).1 := fun t ht =>
    (StripBox.mem_connectedComponentIn_boundary_iff (StripBox.box_mem_boundary c true ht _)).2 rfl
  have hlt : ∀ t : I, ((StripBox.box c false (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 : ℝ) < (StripBox.box c true (t,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I))).2 :=
    fun t => by
      rw [StripBox.box_snd_core, StripBox.box_snd_core]
      norm_num [StripBox.elev]
  have hl : ((e (StripBox.box c false (0, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).2 : ℝ) < (e (StripBox.box c true (0,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).2 :=
    hord false true 0 h0 0 h0 (hsame 0 h0) (hlt 0)
  have hr : ((e (StripBox.box c false (1, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).2 : ℝ) < (e (StripBox.box c true (1,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).2 :=
    hord false true 1 h1 1 h1 (hsame 1 h1) (hlt 1)
  -- so the lower arc starts at the crossed arc over `y = 0` and ends at the one over `y = 1`
  have hA0 : (e (StripBox.box c false (0, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1.2 = 0 := by
    rcases left_of_mem_core_crossedArcs (hcore false 0) (by rw [hx false 0 h0]; norm_num) with
      ⟨hy, -⟩ | ⟨-, hz⟩
    · exact hy
    · rcases left_of_mem_core_crossedArcs (hcore true 0) (by rw [hx true 0 h0]; norm_num) with
        ⟨-, hz'⟩ | ⟨-, hz'⟩ <;>
      · rw [hz, hz'] at hl
        norm_num at hl
  have hA1 : (e (StripBox.box c false (1, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1.2 = 1 := by
    rcases right_of_mem_core_crossedArcs (hcore false 1) (by rw [hx false 1 h1]; norm_num) with
      ⟨-, hz⟩ | ⟨hy, -⟩
    · rcases right_of_mem_core_crossedArcs (hcore true 1) (by rw [hx true 1 h1]; norm_num) with
        ⟨-, hz'⟩ | ⟨-, hz'⟩ <;>
      · rw [hz, hz'] at hr
        norm_num at hr
    · exact hy
  -- which the connectedness of the arc forbids
  have hcont : Continuous fun t : I => (e (StripBox.box c false (t,
      (⟨1 / 2, by norm_num, by norm_num⟩ : I), (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1.2 :=
    continuous_snd.comp (continuous_fst.comp (e.continuous.comp
      ((StripBox.box c false).continuous.comp (by fun_prop))))
  obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hcont
    (show (1 / 2 : ℝ) ∈ Icc _ _ by rw [hA0, hA1]; norm_num)
  have ht' : (e (StripBox.box c false (t, (⟨1 / 2, by norm_num, by norm_num⟩ : I),
      (⟨1 / 2, by norm_num, by norm_num⟩ : I)))).1.2 = 1 / 2 := ht
  rcases snd_fst_of_mem_core_crossedArcs (hcore false t) with h2 | h2 <;> rw [ht'] at h2 <;>
    norm_num at h2

end Strip

end BoundaryFramedLinkSanity

end

/-! ### Framed links with boundary: isotopy is an equivalence relation -/

namespace BoundaryFramedLinkSanity

open Set unitInterval Topology
open scoped Manifold

section Equivalence

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓢 : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- The middle of the unit interval is the middle of the band. -/
theorem band_half : FramedLink.band (⟨1 / 2, by norm_num, by norm_num⟩ : I) =
    (⟨1 / 2, by norm_num, by norm_num⟩ : I) :=
  Subtype.ext (by
    show (1 + 2 * (1 / 2 : ℝ)) / 4 = 1 / 2
    norm_num)

/-- The band is a continuous reparametrisation. -/
theorem continuous_band : Continuous FramedLink.band :=
  Continuous.subtype_mk (by fun_prop) _

/-- The points of the ribbon of a framed link which lie over the boundary of the surface are the
points of the end segments of its arcs. -/
theorem ribbon_inter_boundary (L : BoundaryFramedLink 𝓢 S) :
    L.ribbon ∩ {p | p.1 ∈ 𝓢.boundary S} =
      {x | ∃ k, ∃ t ∈ ({0, 1} : Set I), ∃ s, L.arc k (t, FramedLink.band s,
        (⟨1 / 2, by norm_num, by norm_num⟩ : I)) = x} := by
  have hdisj := Set.disjoint_left.1 (𝓢.disjoint_interior_boundary (M := S))
  ext x
  constructor
  · rintro ⟨hx | hx, hb⟩
    · obtain ⟨k, θ, s, rfl⟩ := hx
      exact absurd hb (hdisj (L.isBoundaryFramed.2.1 k _))
    · obtain ⟨k, t, s, rfl⟩ := hx
      by_cases h0 : t = 0
      · exact ⟨k, t, Or.inl h0, s, rfl⟩
      by_cases h1 : t = 1
      · exact ⟨k, t, Or.inr h1, s, rfl⟩
      exact absurd hb (hdisj (L.isBoundaryFramed.2.2.1 k t _ (unitInterval.pos_iff_ne_zero.2 h0)
        (unitInterval.lt_one_iff_ne_one.2 h1)))
  · rintro ⟨k, t, ht, s, rfl⟩
    exact ⟨Or.inr ⟨k, t, s, rfl⟩, (L.isBoundaryFramed.2.2.2 k t ht).1 _⟩

/-- A homeomorphism of the thickened surface which keeps the part over the boundary and carries
the ribbon of a framed link onto the ribbon of another one carries end segments to end segments:
its inverse maps every end segment of an arc of the second link into one end segment of an arc of
the first. -/
theorem exists_end_segment [T2Space S]
    (hS : ∀ (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1),
      (e p).1 ∈ 𝓢.boundary S ↔ p.1 ∈ 𝓢.boundary S)
    {L L' : BoundaryFramedLink 𝓢 S} (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1))
    (hr : e '' L.ribbon = L'.ribbon) (k' : L'.κ) {t' : I} (ht' : t' ∈ ({0, 1} : Set I)) :
    ∃ k, ∃ t ∈ ({0, 1} : Set I), ∀ s' : I, ∃ s : I,
      L.arc k (t, FramedLink.band s, (⟨1 / 2, by norm_num, by norm_num⟩ : I)) =
        e.symm (L'.arc k' (t', FramedLink.band s', (⟨1 / 2, by norm_num, by norm_num⟩ : I))) := by
  have := L.fintypeκ
  set h : I := (⟨1 / 2, by norm_num, by norm_num⟩ : I) with hh
  -- every point of the segment goes to a point of some end segment of the first link
  have hmem : ∀ s' : I, ∃ k, ∃ t ∈ ({0, 1} : Set I), ∃ s,
      L.arc k (t, FramedLink.band s, h) = e.symm (L'.arc k' (t', FramedLink.band s', h)) := by
    intro s'
    have hx : e.symm (L'.arc k' (t', FramedLink.band s', h)) ∈
        L.ribbon ∩ {p | p.1 ∈ 𝓢.boundary S} := by
      constructor
      · have h1 : L'.arc k' (t', FramedLink.band s', h) ∈ e '' L.ribbon := by
          rw [hr]
          exact Or.inr ⟨k', t', s', rfl⟩
        obtain ⟨y, hy, hye⟩ := h1
        rw [← hye, e.symm_apply_apply]
        exact hy
      · exact (hS e.symm _).2 ((L'.isBoundaryFramed.2.2.2 k' t' ht').1 _)
    rw [ribbon_inter_boundary] at hx
    exact hx
  obtain ⟨k₀, t₀, ht₀, s₀, h₀⟩ := hmem h
  have hcont : ∀ (k : L.κ) (t : I), Continuous fun s : I => L.arc k (t, FramedLink.band s, h) :=
    fun k t => (L.arc k).continuous.comp (by
      have := continuous_band
      fun_prop)
  have hT : IsPreconnected (range fun s' : I =>
      e.symm (L'.arc k' (t', FramedLink.band s', h))) :=
    isPreconnected_range (e.symm.continuous.comp ((L'.arc k').continuous.comp (by
      have := continuous_band
      fun_prop)))
  set U : Set (S × Ioo (-1 : ℝ) 1) := range fun s : I => L.arc k₀ (t₀, FramedLink.band s, h)
    with hU
  set J : Set (L.κ × I) := {j | j.2 ∈ ({0, 1} : Set I) ∧ j ≠ (k₀, t₀)} with hJ
  set V : Set (S × Ioo (-1 : ℝ) 1) :=
    ⋃ j ∈ J, range fun s : I => L.arc j.1 (j.2, FramedLink.band s, h) with hV
  have hUc : IsClosed U := (isCompact_range (hcont k₀ t₀)).isClosed
  have hJf : J.Finite :=
    ((Set.finite_univ (α := L.κ)).prod (Set.toFinite ({0, 1} : Set I))).subset
      fun j hj => ⟨mem_univ _, hj.1⟩
  have hVc : IsClosed V :=
    hJf.isClosed_biUnion fun j _ => (isCompact_range (hcont j.1 j.2)).isClosed
  have hUV : ∀ x, x ∈ U → x ∈ V → False := by
    rintro x ⟨s, rfl⟩ hxV
    obtain ⟨j, hj, s₁, hs₁⟩ := mem_iUnion₂.1 hxV
    have hinj := L.isBoundaryFramed.1 (a₁ := Sum.inr (j.1, (j.2, FramedLink.band s₁, h)))
      (a₂ := Sum.inr (k₀, (t₀, FramedLink.band s, h))) hs₁
    have h2 := Sum.inr_injective hinj
    have e1 : j.1 = k₀ := congrArg Prod.fst h2
    have e2 : j.2 = t₀ := congrArg (fun q : L.κ × I × I × I => q.2.1) h2
    exact hj.2 (Prod.ext e1 e2)
  have hsub : (range fun s' : I => e.symm (L'.arc k' (t', FramedLink.band s', h))) ⊆ U ∪ V := by
    rintro _ ⟨s', rfl⟩
    obtain ⟨k, t, ht, s, hks⟩ := hmem s'
    by_cases hkt : (k, t) = (k₀, t₀)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hkt
      exact Or.inl ⟨s, hks⟩
    · exact Or.inr (mem_iUnion₂.2 ⟨(k, t), ⟨ht, hkt⟩, s, hks⟩)
  have hempty : (range fun s' : I => e.symm (L'.arc k' (t', FramedLink.band s', h))) ∩ (U ∩ V) =
      ∅ := by
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
    rintro ⟨-, hxU, hxV⟩
    exact hUV x hxU hxV
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hT U V hUc hVc hsub hempty with hTU | hTV
  · refine ⟨k₀, t₀, ht₀, fun s' => ?_⟩
    obtain ⟨s, hs⟩ := hTU ⟨s', rfl⟩
    exact ⟨s, hs⟩
  · exact (hUV _ ⟨s₀, h₀⟩ (hTV ⟨h, rfl⟩)).elim

/-- **Moving a second framed link along the isotopy of a first one.**  Let a homeomorphism `e`
of the thickened surface carry the ribbon and the core of a framed link `L` onto those of a
framed link `L'`, the bands of `L` moved by `e` meeting the three requirements; let a second
homeomorphism `f` move the bands of `L` to bands which meet the three requirements.  Then
`f ∘ e⁻¹` moves the bands of `L'` to bands which meet the three requirements, provided the
homeomorphisms of the thickened surface keep the part over the boundary. -/
theorem isBoundaryFramed_comp_symm [T2Space S]
    (hS : ∀ (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1),
      (e p).1 ∈ 𝓢.boundary S ↔ p.1 ∈ 𝓢.boundary S)
    {L L' : BoundaryFramedLink 𝓢 S} (e f : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1))
    (φe φf g : C(S × Ioo (-1 : ℝ) 1, S × Ioo (-1 : ℝ) 1))
    (he : ∀ x, φe x = e x) (hf : ∀ x, φf x = f x) (hg : ∀ x, g x = f (e.symm x))
    (hr : e '' L.ribbon = L'.ribbon) (hc : e '' L.core = L'.core)
    (hbe : IsBoundaryFramed 𝓢 (fun k => φe.comp (L.closed k)) fun k => φe.comp (L.arc k))
    (hbf : IsBoundaryFramed 𝓢 (fun k => φf.comp (L.closed k)) fun k => φf.comp (L.arc k)) :
    IsBoundaryFramed 𝓢 (fun k => g.comp (L'.closed k)) fun k => g.comp (L'.arc k) := by
  set h : I := (⟨1 / 2, by norm_num, by norm_num⟩ : I) with hh
  have hband : FramedLink.band h = h := band_half
  have hint : ∀ (w : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1),
      p.1 ∈ 𝓢.interior S → (w p).1 ∈ 𝓢.interior S := by
    intro w p hp
    rw [← ModelWithCorners.compl_boundary] at hp ⊢
    exact fun hb => hp ((hS w p).1 hb)
  have hgG : ∀ x, g x = (e.symm.trans f) x := hg
  have hginj : Function.Injective g := fun x y hxy =>
    (e.symm.trans f).injective ((hgG x).symm.trans (hxy.trans (hgG y)))
  refine ⟨?_, fun k x => ?_, fun k t x h0 h1 => ?_, fun k t ht => ?_⟩
  · rintro (⟨k, x⟩ | ⟨k, x⟩) (⟨k', x'⟩ | ⟨k', x'⟩) hxy
    · exact L'.isBoundaryFramed.1 (a₁ := Sum.inl (k, x)) (a₂ := Sum.inl (k', x')) (hginj hxy)
    · exact L'.isBoundaryFramed.1 (a₁ := Sum.inl (k, x)) (a₂ := Sum.inr (k', x')) (hginj hxy)
    · exact L'.isBoundaryFramed.1 (a₁ := Sum.inr (k, x)) (a₂ := Sum.inl (k', x')) (hginj hxy)
    · exact L'.isBoundaryFramed.1 (a₁ := Sum.inr (k, x)) (a₂ := Sum.inr (k', x')) (hginj hxy)
  · show (g (L'.closed k x)).1 ∈ _
    rw [hgG]
    exact hint _ _ (L'.isBoundaryFramed.2.1 k x)
  · show (g (L'.arc k (t, x))).1 ∈ _
    rw [hgG]
    exact hint _ _ (L'.isBoundaryFramed.2.2.1 k t x h0 h1)
  -- the end segment of the arc `k` of `L'` at `t` comes from one end segment of `L`
  obtain ⟨k₀, t₀, ht₀, hseg⟩ := exists_end_segment hS e hr k ht
  choose ρ hρ using hseg
  have hgρ : ∀ s', g (L'.arc k (t, FramedLink.band s', h)) =
      φf (L.arc k₀ (t₀, FramedLink.band (ρ s'), h)) := fun s' => by rw [hg, ← hρ, hf]
  -- the ends of the cores of `L'` come from ends of the cores of `L`
  have hcore : ∀ (k : L'.κ) (t : I), t ∈ ({0, 1} : Set I) →
      ∃ k₁, ∃ t₁ ∈ ({0, 1} : Set I), L.arc k₁ (t₁, h, h) = e.symm (L'.arc k (t, h, h)) := by
    intro k t ht
    have hx : e.symm (L'.arc k (t, h, h)) ∈ L.core ∩ {p | p.1 ∈ 𝓢.boundary S} := by
      constructor
      · have h1 : L'.arc k (t, h, h) ∈ e '' L.core := by
          rw [hc]
          exact Or.inr ⟨k, t, rfl⟩
        obtain ⟨y, hy, hye⟩ := h1
        rw [← hye, e.symm_apply_apply]
        exact hy
      · exact (hS e.symm _).2 ((L'.isBoundaryFramed.2.2.2 k t ht).1 _)
    rw [core_inter_boundary] at hx
    exact hx
  refine ⟨fun x => ?_, fun s => ?_, fun s s' hss => ?_, fun k' t' ht' hne hcomp => ?_⟩
  · show (g (L'.arc k (t, x))).1 ∈ _
    rw [hgG]
    exact (hS _ _).2 ((L'.isBoundaryFramed.2.2.2 k t ht).1 x)
  · show (g (L'.arc k (t, FramedLink.band s, h))).1 = (g (L'.arc k (t, h, h))).1
    have e1 : (φf (L.arc k₀ (t₀, FramedLink.band (ρ s), h))).1 = (φf (L.arc k₀ (t₀, h, h))).1 :=
      (hbf.2.2.2 k₀ t₀ ht₀).2.1 (ρ s)
    have e2 : (φf (L.arc k₀ (t₀, FramedLink.band (ρ h), h))).1 = (φf (L.arc k₀ (t₀, h, h))).1 :=
      (hbf.2.2.2 k₀ t₀ ht₀).2.1 (ρ h)
    have e3 : g (L'.arc k (t, h, h)) = φf (L.arc k₀ (t₀, FramedLink.band (ρ h), h)) := by
      rw [← hgρ, hband]
    rw [hgρ, e3, e1, e2]
  · show ((g (L'.arc k (t, FramedLink.band s, h))).2 : ℝ) <
      (g (L'.arc k (t, FramedLink.band s', h))).2
    rw [hgρ, hgρ]
    have hρlt : ρ s < ρ s' := by
      by_contra hcon
      have hle : ρ s' ≤ ρ s := not_lt.1 hcon
      have h1 : ((L'.arc k (t, FramedLink.band s, h)).2 : ℝ) <
          (L'.arc k (t, FramedLink.band s', h)).2 :=
        (L'.isBoundaryFramed.2.2.2 k t ht).2.2.1 s s' hss
      have hes : ∀ r, L'.arc k (t, FramedLink.band r, h) =
          φe (L.arc k₀ (t₀, FramedLink.band (ρ r), h)) := fun r => by
        rw [he, hρ, e.apply_symm_apply]
      rw [hes s, hes s'] at h1
      rcases hle.lt_or_eq with hlt | heq
      · have h2 : ((φe (L.arc k₀ (t₀, FramedLink.band (ρ s'), h))).2 : ℝ) <
            (φe (L.arc k₀ (t₀, FramedLink.band (ρ s), h))).2 :=
          (hbe.2.2.2 k₀ t₀ ht₀).2.2.1 (ρ s') (ρ s) hlt
        exact lt_asymm h1 h2
      · rw [heq] at h1
        exact lt_irrefl _ h1
    exact (hbf.2.2.2 k₀ t₀ ht₀).2.2.1 (ρ s) (ρ s') hρlt
  · obtain ⟨k₁, t₁, ht₁, h₁⟩ := hcore k t ht
    obtain ⟨k₁', t₁', ht₁', h₁'⟩ := hcore k' t' ht'
    have hne₁ : (k₁, t₁) ≠ (k₁', t₁') := by
      intro heq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      have h2 : L'.arc k (t, h, h) = L'.arc k' (t', h, h) :=
        e.symm.injective (h₁.symm.trans h₁')
      have hinj := L'.isBoundaryFramed.1 (a₁ := Sum.inr (k, (t, h, h)))
        (a₂ := Sum.inr (k', (t', h, h))) h2
      have h3 := Sum.inr_injective hinj
      have e1 : k = k' := congrArg Prod.fst h3
      have e2 : t = t' := congrArg (fun q : L'.κ × I × I × I => q.2.1) h3
      exact hne (Prod.ext e1 e2)
    have hg₁ : g (L'.arc k (t, h, h)) = φf (L.arc k₁ (t₁, h, h)) := by rw [hg, ← h₁, hf]
    have hg₁' : g (L'.arc k' (t', h, h)) = φf (L.arc k₁' (t₁', h, h)) := by rw [hg, ← h₁', hf]
    show (g (L'.arc k (t, h, h))).2 ≠ (g (L'.arc k' (t', h, h))).2
    rw [hg₁, hg₁']
    refine (hbf.2.2.2 k₁ t₁ ht₁).2.2.2 k₁' t₁' ht₁' hne₁ ?_
    show (φf (L.arc k₁ (t₁, h, h))).1 ∈
      connectedComponentIn (𝓢.boundary S) (φf (L.arc k₁' (t₁', h, h))).1
    rw [← hg₁, ← hg₁']
    exact hcomp

/-- The three requirements on moved bands depend on the values of the map only. -/
theorem isBoundaryFramed_congr_map {L : BoundaryFramedLink 𝓢 S}
    {g g' : C(S × Ioo (-1 : ℝ) 1, S × Ioo (-1 : ℝ) 1)} (hgg : ∀ x, g x = g' x)
    (h : IsBoundaryFramed 𝓢 (fun k => g.comp (L.closed k)) fun k => g.comp (L.arc k)) :
    IsBoundaryFramed 𝓢 (fun k => g'.comp (L.closed k)) fun k => g'.comp (L.arc k) := by
  have hg : g = g' := ContinuousMap.ext hgg
  rw [← hg]
  exact h

/-- **Isotopy of framed links is symmetric** on a Hausdorff surface, with or without boundary,
whenever the homeomorphisms of the thickened surface keep the part over the boundary: the
isotopy is run backwards after the inverse of its last homeomorphism, and the bands of the
second link meet the three requirements all along, by `isBoundaryFramed_comp_symm`. -/
theorem isotopic_symm_of_forall_homeomorph [T2Space S]
    (hS : ∀ (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1),
      (e p).1 ∈ 𝓢.boundary S ↔ p.1 ∈ 𝓢.boundary S)
    {L L' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') : L'.Isotopic L := by
  obtain ⟨φ, ⟨F⟩, hr, hc⟩ := h
  obtain ⟨⟨e, he⟩, hbe⟩ := F.prop' 1
  have heq : ∀ x, e x = φ x := fun x => (congrFun he x).trans (F.apply_one x)
  have hφ : (φ : S × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1) = e := funext fun x => (heq x).symm
  rw [hφ] at hr hc
  refine ⟨⟨e.symm, e.symm.continuous⟩, ⟨?_⟩, ?_, ?_⟩
  · refine
      { toFun := fun q => F (σ q.1, e.symm q.2)
        continuous_toFun := F.continuous.comp (by fun_prop)
        map_zero_left := fun x => ?_
        map_one_left := fun x => ?_
        prop' := fun τ => ?_ }
    · show F (σ 0, e.symm x) = x
      rw [unitInterval.symm_zero, F.apply_one, ← heq, e.apply_symm_apply]
    · show F (σ 1, e.symm x) = e.symm x
      rw [unitInterval.symm_one, F.apply_zero]
      rfl
    · obtain ⟨⟨eτ, heτ⟩, hbτ⟩ := F.prop' (σ τ)
      have hτ : ∀ x, (e.symm.trans eτ) x = F (σ τ, e.symm x) := fun x => congrFun heτ (e.symm x)
      exact ⟨⟨e.symm.trans eτ, funext hτ⟩,
        isBoundaryFramed_comp_symm hS e eτ _ _ _ (fun x => (congrFun he x).symm)
          (fun x => (congrFun heτ x).symm) (fun x => (hτ x).symm) hr hc hbe hbτ⟩
  · show e.symm '' L'.ribbon = L.ribbon
    rw [← hr, image_image]
    simp
  · show e.symm '' L'.core = L.core
    rw [← hc, image_image]
    simp

/-- **Isotopy of framed links is transitive** on a Hausdorff surface, with or without boundary,
whenever the homeomorphisms of the thickened surface keep the part over the boundary: the two
isotopies are run one after the other, and the bands of the first link meet the three
requirements all along the second isotopy, by `isBoundaryFramed_comp_symm`. -/
theorem isotopic_trans_of_forall_homeomorph [T2Space S]
    (hS : ∀ (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1),
      (e p).1 ∈ 𝓢.boundary S ↔ p.1 ∈ 𝓢.boundary S)
    {L L' L'' : BoundaryFramedLink 𝓢 S} (h : L.Isotopic L') (h' : L'.Isotopic L'') :
    L.Isotopic L'' := by
  obtain ⟨φ, ⟨F⟩, hr, hc⟩ := h
  obtain ⟨ψ, ⟨G⟩, hr', hc'⟩ := h'
  obtain ⟨⟨e₁, he₁⟩, hb₁⟩ := F.prop' 1
  have heq₁ : ∀ x, e₁ x = φ x := fun x => (congrFun he₁ x).trans (F.apply_one x)
  have hφ : (φ : S × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1) = e₁ :=
    funext fun x => (heq₁ x).symm
  have hr₁ : e₁ '' L.ribbon = L'.ribbon := hφ ▸ hr
  have hc₁ : e₁ '' L.core = L'.core := hφ ▸ hc
  -- the inverse of the last homeomorphism of the first isotopy moves the bands of `L'` to bands
  -- which meet the three requirements
  have hb' : IsBoundaryFramed 𝓢
      (fun k => (⟨e₁.symm, e₁.symm.continuous⟩ :
        C(S × Ioo (-1 : ℝ) 1, S × Ioo (-1 : ℝ) 1)).comp (L'.closed k))
      fun k => (⟨e₁.symm, e₁.symm.continuous⟩ :
        C(S × Ioo (-1 : ℝ) 1, S × Ioo (-1 : ℝ) 1)).comp (L'.arc k) :=
    isBoundaryFramed_comp_symm hS e₁ (Homeomorph.refl _) _ (ContinuousMap.id _) _
      (fun x => (congrFun he₁ x).symm) (fun x => rfl) (fun x => rfl) hr₁ hc₁ hb₁
      L.isBoundaryFramed
  have hr₂ : e₁.symm '' L'.ribbon = L.ribbon := by
    rw [← hr₁, image_image]
    simp
  have hc₂ : e₁.symm '' L'.core = L.core := by
    rw [← hc₁, image_image]
    simp
  refine ⟨ψ.comp φ, ⟨?_⟩, ?_, ?_⟩
  · -- the second isotopy, after the last map of the first
    let G' : ContinuousMap.Homotopy φ (ψ.comp φ) :=
      { toFun := fun q => G (q.1, φ q.2)
        continuous_toFun := G.continuous.comp (by fun_prop)
        map_zero_left := fun x => by
          show G (0, φ x) = φ x
          rw [G.apply_zero]
          rfl
        map_one_left := fun x => by
          show G (1, φ x) = ψ (φ x)
          rw [G.apply_one] }
    refine { toHomotopy := F.toHomotopy.trans G', prop' := fun τ => ?_ }
    by_cases hτ : (τ : ℝ) ≤ 1 / 2
    · obtain ⟨⟨e, he⟩, hb⟩ := F.prop'
        ⟨2 * τ, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨τ.2.1, hτ⟩⟩
      have hst : ∀ x, F (⟨2 * τ, (unitInterval.mul_pos_mem_iff zero_lt_two).2 ⟨τ.2.1, hτ⟩⟩, x) =
          (F.toHomotopy.trans G') (τ, x) := fun x => by
        rw [ContinuousMap.Homotopy.trans_apply, dif_pos hτ]
        rfl
      exact ⟨⟨e, funext fun x => (congrFun he x).trans (hst x)⟩,
        isBoundaryFramed_congr_map hst hb⟩
    · obtain ⟨⟨e₂, he₂⟩, hb₂⟩ := G.prop'
        ⟨2 * τ - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 hτ).le, τ.2.2⟩⟩
      have hst : ∀ x, (F.toHomotopy.trans G') (τ, x) = e₂ (e₁ x) := fun x => by
        rw [ContinuousMap.Homotopy.trans_apply, dif_neg hτ]
        show G (_, φ x) = e₂ (e₁ x)
        rw [heq₁]
        exact (congrFun he₂ (φ x)).symm
      exact ⟨⟨e₁.trans e₂, funext fun x => (hst x).symm⟩,
        isBoundaryFramed_comp_symm hS e₁.symm e₂ _ _ _ (fun x => rfl)
          (fun x => (congrFun he₂ x).symm) hst hr₂ hc₂ hb' hb₂⟩
  · rw [ContinuousMap.coe_comp, image_comp, hr, hr']
  · rw [ContinuousMap.coe_comp, image_comp, hc, hc']

/-- Homeomorphisms of the thickened surface keep the part over the boundary as soon as that
part is the boundary of the thickened surface as a topological manifold of some dimension: the
boundary of a topological manifold is kept by every homeomorphism (invariance of domain). -/
theorem homeomorph_mem_boundary_iff {n : ℕ} [NeZero n]
    (hn : ∀ p : S × Ioo (-1 : ℝ) 1,
      p.1 ∈ 𝓢.boundary S ↔ p ∈ TopManifold.boundary n (S × Ioo (-1 : ℝ) 1))
    (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1) :
    (e p).1 ∈ 𝓢.boundary S ↔ p.1 ∈ 𝓢.boundary S := by
  rw [hn, hn]
  exact TopManifold.mem_boundary_iff_of_isOpenEmbedding e.isOpenEmbedding p

/-- Every point of the open interval `(-1, 1)` has a chart into the real line. -/
theorem exists_chart_Ioo (r : Ioo (-1 : ℝ) 1) :
    ∃ φ : OpenPartialHomeomorph (Ioo (-1 : ℝ) 1) (EuclideanSpace ℝ (Fin 1)), r ∈ φ.source := by
  have e : EuclideanSpace ℝ (Fin 1) ≃ₜ ℝ :=
    (EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans (Homeomorph.funUnique (Fin 1) ℝ)
  have h : IsOpenEmbedding fun s : Ioo (-1 : ℝ) 1 => e.symm s :=
    e.symm.isOpenEmbedding.comp isOpen_Ioo.isOpenEmbedding_subtypeVal
  have : Nonempty (Ioo (-1 : ℝ) 1) := ⟨r⟩
  exact ⟨h.toOpenPartialHomeomorph _, by simp⟩

end Equivalence

section Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **Homeomorphisms of a thickened surface keep the part over the boundary of the surface**,
for every surface with boundary (a space with an atlas of charts in the closed half-plane): that
part is the boundary of the thickened surface `S × (-1, 1)`, a topological 3-manifold. -/
theorem homeomorph_mem_boundary_iff_of_surface
    (e : (S × Ioo (-1 : ℝ) 1) ≃ₜ (S × Ioo (-1 : ℝ) 1)) (p : S × Ioo (-1 : ℝ) 1) :
    (e p).1 ∈ (𝓡∂ 2).boundary S ↔ p.1 ∈ (𝓡∂ 2).boundary S := by
  refine homeomorph_mem_boundary_iff (n := 2 + 1) (fun q => ?_) e p
  rw [← TopManifold.boundary_eq_modelBoundary]
  exact (TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := q.1) (x := q.2)
    ⟨chartAt (EuclideanHalfSpace 2) q.1, mem_chart_source _ q.1⟩ (exists_chart_Ioo q.2)).symm

/-- **Isotopy of framed links is an equivalence relation** over every Hausdorff surface with
boundary, the setting of the source (where the boundary is never empty). -/
theorem isotopic_equivalence [T2Space S] :
    Equivalence (BoundaryFramedLink.Isotopic (𝓢 := 𝓡∂ 2) (S := S)) :=
  ⟨isotopic_refl, isotopic_symm_of_forall_homeomorph homeomorph_mem_boundary_iff_of_surface,
    isotopic_trans_of_forall_homeomorph homeomorph_mem_boundary_iff_of_surface⟩

end Surface

section StripEquivalence

attribute [local instance] StripBox.fact_neg_one_lt_one StripBox.fact_neg_one_le_one

/-- Homeomorphisms of the thickened strip keep the part over the two boundary lines of the
strip `[-1, 1] × ℝ`, which is the boundary of the thickened strip as a topological
3-manifold. -/
theorem homeomorph_mem_boundary_iff_strip
    (e : ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) ≃ₜ ((Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1))
    (p : (Icc (-1 : ℝ) 1 × ℝ) × Ioo (-1 : ℝ) 1) :
    (e p).1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) ↔
      p.1 ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (-1 : ℝ) 1 × ℝ) := by
  refine homeomorph_mem_boundary_iff (n := 1 + 2) (fun q => ?_) e p
  rw [ModelWithCorners.boundary_of_boundaryless_right, ← TopManifold.boundary_eq_modelBoundary]
  have h1 : (q.1.1, (q.1.2, q.2)) ∈
      TopManifold.boundary (1 + 2) (Icc (-1 : ℝ) 1 × (ℝ × Ioo (-1 : ℝ) 1)) ↔
        q.1.1 ∈ TopManifold.boundary 1 (Icc (-1 : ℝ) 1) :=
    TopManifold.mem_boundary_prod_iff (k := 1) (m := 2)
      ⟨chartAt (EuclideanHalfSpace 1) q.1.1, mem_chart_source _ _⟩
      (TopManifold.exists_chart_prod (k := 1) (m := 1)
        ⟨((EuclideanSpace.equiv (Fin 1) ℝ).toHomeomorph.trans
          (Homeomorph.funUnique (Fin 1) ℝ)).symm.toOpenPartialHomeomorph, mem_univ _⟩
        (exists_chart_Ioo q.2))
  have h2 := TopManifold.mem_boundary_iff_of_isOpenEmbedding (n := 1 + 2)
    (Homeomorph.prodAssoc (Icc (-1 : ℝ) 1) ℝ (Ioo (-1 : ℝ) 1)).isOpenEmbedding q
  rw [← h2]
  exact (Set.mem_prod.trans (and_iff_left (mem_univ _))).trans h1.symm

/-- **Over the strip, isotopy of framed links is an equivalence relation.** -/
theorem isotopic_equivalence_strip :
    Equivalence (BoundaryFramedLink.Isotopic (𝓢 := (𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (S := Icc (-1 : ℝ) 1 × ℝ)) :=
  ⟨isotopic_refl, isotopic_symm_of_forall_homeomorph homeomorph_mem_boundary_iff_strip,
    isotopic_trans_of_forall_homeomorph homeomorph_mem_boundary_iff_strip⟩

/-- The two crossed arcs are not isotopic to the two level arcs across the strip, in either
direction: they lie in another isotopy class. -/
theorem not_isotopic_crossedArcs_stripArcs (c : ℝ) :
    ¬ crossedArcs.Isotopic (stripArcs c) ∧ ¬ (stripArcs c).Isotopic crossedArcs :=
  ⟨fun h => not_isotopic_stripArcs_crossedArcs c (isotopic_equivalence_strip.symm h),
    not_isotopic_stripArcs_crossedArcs c⟩

end StripEquivalence

end BoundaryFramedLinkSanity
