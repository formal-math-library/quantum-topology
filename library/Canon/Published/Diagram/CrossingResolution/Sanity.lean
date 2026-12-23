import Canon.Published.Diagram.CrossingResolution
import Canon.GaussDiagram.Formula.Witnesses.TrefoilDouble
import Canon.Lemmas.Checks.GaussDiagram.SingularLongKnots
import Canon.Lemmas.GaussDiagram.Formula.ResolutionExists
import Mathlib

/-!
# Tests for crossing resolutions

* The crossings of a crossing resolution are those of the singular knot and one for each double
  point; the resolution determines the choices.
* The trefoil with two double points has four crossing resolutions, one for each pair of choices.
* For a singular long knot in the plane the crossing resolutions are the long knots above this plane
  curve with the chosen upper branches.
* A singular long knot whose projection is a knot diagram has a crossing resolution for all choices,
  and it is unique up to isotopy.
* Up to isotopy the crossing resolutions are the resolutions into positive and negative crossings.
-/

namespace Published.Diagram.CrossingResolutionSanity

open _root_.Diagram Knot Knot.LongKnot Set Filter Topology
open scoped ContDiff

variable {k : ℕ} {K : SingularLongKnot k} {σ σ' : Fin k → Bool} {L L' : LongKnot} {s t : ℝ}

/-! ### The crossings of a crossing resolution -/

/-- Two points over the same point of the plane which have the same height are equal. -/
theorem eq_of_vertProj_eq {p q : EuclideanSpace ℝ (Fin 3)} (h : vertProj p = vertProj q)
    (h2 : p 2 = q 2) : p = q := by
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
  simp only [vertProj, Matrix.cons_val] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- The crossings of a crossing resolution are the crossings of the singular knot, and one crossing
for each of its double points, with the chosen branch above. -/
theorem isCrossing_iff (h : IsCrossingResolution K σ L) :
    IsCrossing L s t ↔
      IsCrossing K.toFun s t ∨ ∃ j, s = K.branch j (σ j) ∧ t = K.branch j !(σ j) := by
  refine ⟨fun hst => ?_, ?_⟩
  · have hp : vertProj (K.toFun s) = vertProj (K.toFun t) := by rw [← h.1, ← h.1, hst.1]
    rcases lt_trichotomy (K.toFun s 2) (K.toFun t 2) with h2 | h2 | h2
    · exact absurd (h.2.2 t s ⟨hp.symm, h2⟩).2 (lt_asymm hst.2)
    · rcases (K.eq_iff' s t).1 (eq_of_vertProj_eq hp h2) with rfl | ⟨j, b, rfl, rfl⟩
      · exact absurd hst.2 (lt_irrefl _)
      · by_cases hb : b = σ j
        · exact Or.inr ⟨j, by rw [hb], by rw [hb]⟩
        · obtain rfl : b = !(σ j) := Bool.eq_not_iff.2 hb
          have h3 := h.2.1 j
          rw [Bool.not_not] at hst
          exact absurd h3.2 (lt_asymm hst.2)
    · exact Or.inl ⟨hp, h2⟩
  · rintro (hst | ⟨j, rfl, rfl⟩)
    · exact h.2.2 s t hst
    · exact h.2.1 j

/-- A crossing resolution determines its choices. -/
theorem choices_eq (h : IsCrossingResolution K σ L) (h' : IsCrossingResolution K σ' L) :
    σ = σ' := by
  funext j
  by_contra hne
  have h2 : (!(σ j)) = σ' j := by cases h1 : σ j <;> cases h3 : σ' j <;> simp_all
  have h3 := h'.2.1 j
  rw [← h2, Bool.not_not] at h3
  exact lt_asymm h3.2 (h.2.1 j).2

/-! ### Examples -/

/-- The projection of a trefoil with three crossings, two of which are double points of the singular
knot: the four members of the family that separates the two double points are its crossing
resolutions. A double point becomes a positive crossing when its second branch is the upper one. -/
theorem isCrossingResolution_trefoil (ε : Fin 2 → Bool) :
    IsCrossingResolution Trefoil.doubleSingular (fun j => !(ε j)) (Trefoil.memberD ε) := by
  have hheight (u : Fin 2 → ℝ) (s t : ℝ) : Trefoil.curveD u t 2 < Trefoil.curveD u s 2 ↔
      0 < Trefoil.coordD u s - Trefoil.coordD u t := by
    simp [Trefoil.curveD]
  refine ⟨fun t => (Trefoil.vertProj_curveD _ t).trans (Trefoil.vertProj_curveD _ t).symm,
    fun j => ⟨?_, (hheight _ _ _).2 ?_⟩, fun s t hst => ⟨?_, (hheight _ _ _).2 ?_⟩⟩
  · have h := (Trefoil.doubleSingular.eq_iff' (Trefoil.pairParam j !(ε j))
      (Trefoil.pairParam j !!(ε j))).2 (Or.inr ⟨j, !(ε j), rfl, rfl⟩)
    exact (Trefoil.vertProj_curveD _ _).trans (((Trefoil.vertProj_curveD 0 _).symm.trans
      (congrArg vertProj h)).trans ((Trefoil.vertProj_curveD 0 _).trans
        (Trefoil.vertProj_curveD _ _).symm))
  · obtain ⟨h1, h2, h3⟩ := Trefoil.pairParam_spec j !(ε j)
    have h6 : (0 : ℝ) < √6 := by positivity
    refine lt_of_lt_of_eq ?_
      ((Trefoil.coordD_sub _ h3 (Trefoil.pairParam_spec j !!(ε j)).2.2).2 j h2 h1).symm
    cases h : ε j <;> simp [Trefoil.pairParam] <;> linarith
  · exact (Trefoil.vertProj_curveD _ _).trans (((Trefoil.vertProj_curveD 0 _).symm.trans
      hst.1).trans ((Trefoil.vertProj_curveD 0 _).trans (Trefoil.vertProj_curveD _ _).symm))
  · have hne : s ≠ t := fun e => (e ▸ hst.2).ne rfl
    have h := (hheight 0 s t).1 hst.2
    obtain ⟨h1, h2, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := Trefoil.crossing_proj hne
      ((Trefoil.vertProj_curveD 0 s).symm.trans (hst.1.trans (Trefoil.vertProj_curveD 0 t)))
    · rw [(Trefoil.coordD_sub _ h1 h2).1 h3 h4] at h ⊢
      exact h
    · obtain ⟨j, hj⟩ := Trefoil.exists_pairSum h4
      rw [(Trefoil.coordD_sub _ h1 h2).2 j h3 hj] at h
      simp at h

/-- The singular trefoil and one of its resolutions determine the choices. -/
theorem isCrossingResolution_trefoil_iff (ε σ : Fin 2 → Bool) :
    IsCrossingResolution Trefoil.doubleSingular σ (Trefoil.memberD ε) ↔ σ = fun j => !(ε j) :=
  ⟨fun h => choices_eq h (isCrossingResolution_trefoil ε),
    fun h => h ▸ isCrossingResolution_trefoil ε⟩

/-- A singular long knot in the plane is a shadow: its crossing resolutions are the long knots above
this plane curve with the chosen upper branches. -/
theorem isCrossingResolution_iff_of_flat (hK : ∀ t, K.toFun t 2 = 0) :
    IsCrossingResolution K σ L ↔ (∀ t, vertProj (L t) = vertProj (K.toFun t)) ∧
      ∀ j, L (K.branch j !(σ j)) 2 < L (K.branch j (σ j)) 2 := by
  refine ⟨fun h => ⟨h.1, fun j => (h.2.1 j).2⟩, fun h => ⟨h.1, fun j => ⟨?_, h.2 j⟩, ?_⟩⟩
  · rw [h.1, h.1, (K.eq_iff' _ _).2 (Or.inr ⟨j, σ j, rfl, rfl⟩)]
  · intro s t hst
    have h2 := hst.2
    rw [hK, hK] at h2
    exact absurd h2 (lt_irrefl _)

/-! ### Existence -/

/-- The curve `f` moved vertically by `φ`. -/
noncomputable def lift (f : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) := f t + φ t • EuclideanSpace.single 2 1

theorem vertProj_lift (f : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) (t : ℝ) :
    vertProj (lift f φ t) = vertProj (f t) := by
  ext i
  fin_cases i <;> simp [vertProj, lift]

theorem lift_apply_two (f : ℝ → EuclideanSpace ℝ (Fin 3)) (φ : ℝ → ℝ) (t : ℝ) :
    lift f φ t 2 = f t 2 + φ t := by
  simp [lift]

theorem contDiff_lift {f : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) : ContDiff ℝ ∞ (lift f φ) :=
  hf.add (hφ.smul contDiff_const)

theorem vertProj_deriv_lift {f : ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hφ : ContDiff ℝ ∞ φ) (t : ℝ) : vertProj (deriv (lift f φ) t) = vertProj (deriv f t) := by
  have h1 : HasDerivAt (fun t => vertProjL (lift f φ t)) (vertProjL (deriv (lift f φ) t)) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t
      ((contDiff_lift hf hφ).differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun t => vertProjL (f t)) (vertProjL (deriv f t)) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t (hf.differentiable (by simp) t).hasDerivAt
  rw [show (fun t => vertProjL (lift f φ t)) = fun t => vertProjL (f t) from
    funext (vertProj_lift f φ)] at h1
  exact h1.unique h2

/-- The parameters over the double points of the projection of a singular long knot are finite in
number, if this projection is immersed with transversal double points. -/
theorem finite_parameters (hK : ∀ t, vertProj (deriv K.toFun t) ≠ 0)
    (htr : ∀ s t, s ≠ t → vertProj (K.toFun s) = vertProj (K.toFun t) →
      LinearIndependent ℝ ![vertProj (deriv K.toFun s), vertProj (deriv K.toFun t)]) :
    {s | ∃ t, s ≠ t ∧ vertProj (K.toFun s) = vertProj (K.toFun t)}.Finite := by
  have h2 : ContDiff ℝ ∞ fun t => -K.toFun t 2 :=
    (contDiff_euclidean.1 K.contDiff' 2).neg
  have hv := vertProj_deriv_lift K.contDiff' h2
  have hf (s t : ℝ) (h : vertProj (K.toFun s) = vertProj (K.toFun t)) :
      lift K.toFun (fun t => -K.toFun t 2) s = lift K.toFun (fun t => -K.toFun t 2) t :=
    eq_of_vertProj_eq (by rw [vertProj_lift, vertProj_lift, h])
      (by simp [lift_apply_two])
  obtain ⟨R, hR⟩ := K.eq_line'
  refine (((Checks.SingularLongKnots.finite_pairs (contDiff_lift K.contDiff' h2)
    (fun t h0 => hK t ?_) (fun s t hst h => ?_) ⟨R, fun t ht => ?_⟩).image Prod.fst).subset ?_)
  · rw [← hv, h0]
    exact vertProjL.map_zero
  · have h3 := htr s t hst (by
      rw [← vertProj_lift K.toFun (fun t => -K.toFun t 2) s, h, vertProj_lift])
    rw [← hv, ← hv] at h3
    refine LinearIndependent.pair_iff.2 fun a b hab => LinearIndependent.pair_iff.1 h3 a b ?_
    have h4 := congrArg vertProjL hab
    rwa [map_add, map_smul, map_smul, map_zero] at h4
  · rw [lift, hR t ht]
    simp [line]
  · rintro s ⟨t, hst, h⟩
    exact ⟨(s, t), ⟨hst, hf s t h⟩, rfl⟩

/-- A singular long knot whose projection is a knot diagram has a crossing resolution for all
choices at its double points. -/
theorem exists_isCrossingResolution (hK : ∀ t, vertProj (deriv K.toFun t) ≠ 0)
    (htr : ∀ s t, s ≠ t → vertProj (K.toFun s) = vertProj (K.toFun t) →
      LinearIndependent ℝ ![vertProj (deriv K.toFun s), vertProj (deriv K.toFun t)])
    (h3 : ∀ s t u, vertProj (K.toFun s) = vertProj (K.toFun t) →
      vertProj (K.toFun t) = vertProj (K.toFun u) → s = t ∨ t = u ∨ s = u) (σ : Fin k → Bool) :
    ∃ L, IsCrossingResolution K σ L := by
  classical
  have hS := finite_parameters hK htr
  obtain ⟨φ, hφ, hφS, R, hR⟩ := GaussWord.exists_smooth_interpolation hS.toFinset
    fun t => if ∃ j, t = K.branch j (σ j) then 1 else 0
  have hval {s t : ℝ} (hst : s ≠ t) (h : vertProj (K.toFun s) = vertProj (K.toFun t)) :
      φ s = if ∃ j, s = K.branch j (σ j) then 1 else 0 := hφS s (hS.mem_toFinset.2 ⟨t, hst, h⟩)
  have hbr (j : Fin k) (b : Bool) : K.toFun (K.branch j b) = K.toFun (K.branch j !b) :=
    (K.eq_iff' _ _).2 (Or.inr ⟨j, b, rfl, rfl⟩)
  -- the heights over the double points of the singular knot
  have hone (j : Fin k) : φ (K.branch j (σ j)) = 1 := by
    rw [hval (K.branch_ne j (σ j)) (congrArg vertProj (hbr j _)), if_pos ⟨j, rfl⟩]
  have hzero (j : Fin k) : φ (K.branch j !(σ j)) = 0 := by
    rw [hval (K.branch_ne j !(σ j)) (congrArg vertProj (hbr j _)), if_neg]
    rintro ⟨i, hi⟩
    obtain ⟨rfl, h⟩ := K.branch_injective' _ _ _ _ hi
    cases h' : σ j <;> simp [h'] at h
  -- the heights over the crossings of the singular knot
  have hcross {s t : ℝ} (h : vertProj (K.toFun s) = vertProj (K.toFun t))
      (hne : K.toFun s ≠ K.toFun t) : φ s = 0 := by
    have hst : s ≠ t := fun e => hne (congrArg _ e)
    rw [hval hst h, if_neg]
    rintro ⟨j, rfl⟩
    rcases h3 (K.branch j !(σ j)) (K.branch j (σ j)) t (by rw [hbr j (σ j)]) h with h4 | h4 | h4
    · exact K.branch_ne j (σ j) h4.symm
    · exact hst h4
    · exact hne ((hbr j (σ j)).trans (congrArg _ h4))
  have hinj : Function.Injective (lift K.toFun φ) := by
    intro s t h
    by_contra hst
    have h1 : vertProj (K.toFun s) = vertProj (K.toFun t) := by
      rw [← vertProj_lift K.toFun φ, h, vertProj_lift]
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [lift_apply_two] at h2
    by_cases hne : K.toFun s = K.toFun t
    · rcases (K.eq_iff' s t).1 hne with h4 | ⟨j, b, rfl, rfl⟩
      · exact hst h4
      · rw [hne] at h2
        by_cases hb : b = σ j
        · rw [hb, hone, hzero] at h2
          linarith
        · obtain rfl : b = !(σ j) := Bool.eq_not_iff.2 hb
          rw [Bool.not_not, hone, hzero] at h2
          linarith
    · rw [hcross h1 hne, hcross h1.symm (Ne.symm hne), add_zero, add_zero] at h2
      exact hne (eq_of_vertProj_eq h1 h2)
  obtain ⟨R', hR'⟩ := K.eq_line'
  refine ⟨⟨lift K.toFun φ, contDiff_lift K.contDiff' hφ, fun t h0 => hK t ?_, hinj,
    max R R', fun t ht => ?_⟩, fun t => vertProj_lift _ _ t, fun j => ⟨?_, ?_⟩,
    fun s t hst => ⟨?_, ?_⟩⟩
  · rw [← vertProj_deriv_lift K.contDiff' hφ, h0]
    exact vertProjL.map_zero
  · simp only [max_le_iff] at ht
    rw [lift, hR t ht.1, hR' t ht.2, zero_smul, add_zero]
  · exact (vertProj_lift _ _ _).trans
      ((congrArg vertProj (hbr j _)).trans (vertProj_lift _ _ _).symm)
  · change lift K.toFun φ _ 2 < lift K.toFun φ _ 2
    rw [lift_apply_two, lift_apply_two, hone, hzero, hbr j (σ j)]
    linarith
  · exact (vertProj_lift _ _ _).trans (hst.1.trans (vertProj_lift _ _ _).symm)
  · have hne : K.toFun s ≠ K.toFun t := fun e => (e ▸ hst.2).ne rfl
    change lift K.toFun φ _ 2 < lift K.toFun φ _ 2
    rw [lift_apply_two, lift_apply_two, hcross hst.1 hne, hcross hst.1.symm hne.symm]
    linarith [hst.2]

/-! ### Uniqueness, and the resolutions into positive and negative crossings -/

/-- The curve with the heights between those of two curves with the same projection. -/
noncomputable def between (f g : ℝ → EuclideanSpace ℝ (Fin 3)) (x t : ℝ) :
    EuclideanSpace ℝ (Fin 3) := (1 - x) • f t + x • g t

theorem vertProj_between {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ t, vertProj (f t) = vertProj (g t)) (x t : ℝ) :
    vertProj (between f g x t) = vertProj (g t) := by
  have h' : vertProjL (f t) = vertProjL (g t) := h t
  change vertProjL ((1 - x) • f t + x • g t) = vertProjL (g t)
  rw [map_add, map_smul, map_smul, h', ← add_smul, sub_add_cancel, one_smul]

theorem contDiff_between {f : ℝ → EuclideanSpace ℝ (Fin 3)} (hf : ContDiff ℝ ∞ f) (L : LongKnot)
    (x : ℝ) : ContDiff ℝ ∞ (between f L x) :=
  ContDiff.add (f := fun t => (1 - x) • f t) (g := fun t => x • L t)
    (hf.const_smul _) (L.contDiff'.const_smul _)

/-- A long knot between two curves with the same immersed projection. -/
noncomputable def betweenKnot (f : ℝ → EuclideanSpace ℝ (Fin 3)) (L : LongKnot) (x : ℝ)
    (hf : ContDiff ℝ ∞ f) (hline : ∃ R : ℝ, ∀ t, R ≤ |t| → f t = line t)
    (hp : ∀ t, vertProj (f t) = vertProj (L t)) (himm : ∀ t, vertProj (deriv L t) ≠ 0)
    (hx : ∀ s t, IsCrossing L s t → (1 - x) * f t 2 + x * L t 2 < (1 - x) * f s 2 + x * L s 2) :
    LongKnot where
  toFun := between f L x
  contDiff' := contDiff_between hf L x
  deriv_ne_zero' t h0 := by
    have h1 : HasDerivAt (between f L x) (deriv (between f L x) t) t :=
      ((contDiff_between hf L x).differentiable (by simp) t).hasDerivAt
    have h2 : HasDerivAt (fun t => vertProjL (between f L x t))
        (vertProjL (deriv (between f L x) t)) t := vertProjL.hasFDerivAt.comp_hasDerivAt t h1
    have h3 : HasDerivAt (fun t => vertProjL (L t)) (vertProjL (deriv L t)) t :=
      vertProjL.hasFDerivAt.comp_hasDerivAt t (L.contDiff'.differentiable (by simp) t).hasDerivAt
    rw [show (fun t => vertProjL (between f L x t)) = fun t => vertProjL (L t) from
      funext (vertProj_between hp x)] at h2
    exact himm t ((h3.unique h2).trans (by rw [h0, map_zero]))
  injective' s t h := by
    by_contra hst
    have h1 : vertProj (L s) = vertProj (L t) := by
      rw [← vertProj_between hp x s, ← vertProj_between hp x t, h]
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h
    simp only [between, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h2
    rcases lt_trichotomy (L s 2) (L t 2) with h3 | h3 | h3
    · exact (hx t s ⟨h1.symm, h3⟩).ne h2
    · exact hst (L.injective' (eq_of_vertProj_eq h1 h3))
    · exact (hx s t ⟨h1, h3⟩).ne' h2
  eq_line' := by
    obtain ⟨R, hR⟩ := hline
    obtain ⟨R', hR'⟩ := L.eq_line'
    refine ⟨max R R', fun t ht => ?_⟩
    simp only [max_le_iff] at ht
    rw [between, hR t ht.1, show L t = line t from hR' t ht.2]
    module

/-- Long knots with the same immersed projection and the same upper branches are isotopic. -/
theorem isotopic_of_isCrossing (hp : ∀ t, vertProj (L' t) = vertProj (L t))
    (himm : ∀ t, vertProj (deriv L t) ≠ 0) (hc : ∀ s t, IsCrossing L s t → IsCrossing L' s t) :
    L'.Isotopic L := by
  have hx (u s t : ℝ) (h : IsCrossing L s t) :
      (1 - Real.smoothTransition u) * L' t 2 + Real.smoothTransition u * L t 2 <
        (1 - Real.smoothTransition u) * L' s 2 + Real.smoothTransition u * L s 2 := by
    have h1 := h.2
    have h2 := (hc s t h).2
    have h3 := Real.smoothTransition.nonneg u
    have h4 := Real.smoothTransition.le_one u
    rcases eq_or_lt_of_le h3 with h5 | h5
    · rw [← h5]; linarith
    · nlinarith [mul_pos h5 (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 h4) (sub_pos.2 h2).le]
  obtain ⟨R, hR⟩ := L.eq_line'
  obtain ⟨R', hR'⟩ := L'.eq_line'
  refine ⟨fun u => betweenKnot L' L (Real.smoothTransition u) L'.contDiff' L'.eq_line' hp himm
    (hx u), ?_, ⟨max R R', fun u t ht => ?_⟩, LongKnot.ext fun t => ?_, LongKnot.ext fun t => ?_⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => Real.smoothTransition p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact ((contDiff_const.sub h1).smul (L'.contDiff'.comp contDiff_snd)).add
      (h1.smul (L.contDiff'.comp contDiff_snd))
  · simp only [max_le_iff] at ht
    change (1 - Real.smoothTransition u) • L'.toFun t + Real.smoothTransition u • L.toFun t = line t
    rw [hR t ht.1, hR' t ht.2]
    module
  · change (1 - Real.smoothTransition 0) • L' t + Real.smoothTransition 0 • L t = L' t
    rw [Real.smoothTransition.zero]
    module
  · change (1 - Real.smoothTransition 1) • L' t + Real.smoothTransition 1 • L t = L t
    rw [Real.smoothTransition.one]
    module

/-- The velocities of a crossing resolution project to those of the singular knot. -/
theorem vertProj_deriv (h : ∀ t, vertProj (L t) = vertProj (K.toFun t)) (t : ℝ) :
    vertProj (deriv L t) = vertProj (deriv K.toFun t) := by
  have h1 : HasDerivAt (fun t => vertProjL (L t)) (vertProjL (deriv L t)) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t (L.contDiff'.differentiable (by simp) t).hasDerivAt
  have h2 : HasDerivAt (fun t => vertProjL (K.toFun t)) (vertProjL (deriv K.toFun t)) t :=
    vertProjL.hasFDerivAt.comp_hasDerivAt t (K.contDiff'.differentiable (by simp) t).hasDerivAt
  rw [show (fun t => vertProjL (L t)) = fun t => vertProjL (K.toFun t) from funext h] at h1
  exact h1.unique h2

/-- If the projection of the singular knot is immersed, the choices determine the crossing
resolution up to isotopy. -/
theorem isotopic (hK : ∀ t, vertProj (deriv K.toFun t) ≠ 0) (h : IsCrossingResolution K σ L)
    (h' : IsCrossingResolution K σ L') : L.Isotopic L' :=
  isotopic_of_isCrossing (fun t => by rw [h.1, h'.1])
    (fun t => by rw [vertProj_deriv h'.1]; exact hK t)
    fun s t hst => (isCrossing_iff h).2 ((isCrossing_iff h').1 hst)

/-- **Crossing resolutions and resolutions into positive and negative crossings.** Let the
projection of the singular knot be immersed, with transversal branches at the double points. Up to
isotopy the crossing resolution with the choices `σ` is the resolution with the signs `ε`, if at
each double point the sign is positive exactly when the upper branch has the lower one pointing to
its left. -/
theorem isotopic_of_isResolution (hK : ∀ t, vertProj (deriv K.toFun t) ≠ 0)
    (hd : ∀ j, planeDet (vertProj (deriv K.toFun (K.branch j true)))
      (vertProj (deriv K.toFun (K.branch j false))) ≠ 0)
    (h : IsCrossingResolution K σ L) {T : (Fin k → Bool) → LongKnot} (hT : K.IsResolution T)
    {ε : Fin k → Bool} (hε : ∀ j, ε j = σ j ↔
      0 < planeDet (vertProj (deriv K.toFun (K.branch j true)))
        (vertProj (deriv K.toFun (K.branch j false)))) : (T ε).Isotopic L := by
  obtain ⟨F, hF, hTF⟩ := hT
  let P : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    (1 - p.2.1) • F (p.1 • SingularLongKnot.corner ε) p.2.2 + p.2.1 • between K.toFun L p.1 p.2.2
  have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.1 := contDiff_fst.comp contDiff_snd
  have ht : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => p.2.2 := contDiff_snd.comp contDiff_snd
  have hP : ContDiff ℝ ∞ P :=
    ((contDiff_const.sub hs).smul (hF.1.comp ((contDiff_fst.smul contDiff_const).prodMk ht))).add
      (hs.smul (((contDiff_const.sub contDiff_fst).smul (K.contDiff'.comp ht)).add
        (contDiff_fst.smul (L.contDiff'.comp ht))))
  obtain ⟨RF, hRF⟩ := hF.2.2.2.1
  obtain ⟨RK, hRK⟩ := K.eq_line'
  obtain ⟨RL, hRL⟩ := L.eq_line'
  have hline : ∀ δ s t, max RF (max RK RL) ≤ |t| → P (δ, s, t) = line t := fun δ s t ht => by
    simp only [max_le_iff] at ht
    simp only [P, between, hRF _ t ht.1, hRK t ht.2.1, show L t = line t from hRL t ht.2.2]
    module
  have h0 : ∀ s t, P (0, s, t) = K.toFun t := fun s t => by
    simp only [P, between, zero_smul, hF.2.1]
    module
  have hw : ∀ s ∈ Icc (0 : ℝ) 1, ∀ j, LinearIndependent ℝ
      ![deriv K.toFun (K.branch j true), deriv K.toFun (K.branch j false),
        deriv (fun x => P (x, s, K.branch j true)) 0 -
          deriv (fun x => P (x, s, K.branch j false)) 0] := by
    intro s hs j
    have hbr : K.toFun (K.branch j true) = K.toFun (K.branch j false) :=
      (K.eq_iff' _ _).2 (Or.inr ⟨j, true, rfl, rfl⟩)
    have hder : ∀ t, deriv (fun x => P (x, s, t)) 0 =
        (1 - s) • deriv (fun x : ℝ => F (x • SingularLongKnot.corner ε) t) 0 +
          s • (L t - K.toFun t) := by
      intro t
      have h1 : DifferentiableAt ℝ (fun x : ℝ => F (x • SingularLongKnot.corner ε) t) 0 :=
        (hF.1.comp ((contDiff_id.smul contDiff_const).prodMk contDiff_const)).differentiable
          (by simp) 0
      have h2 : HasDerivAt (fun x : ℝ => between K.toFun L x t) (L t - K.toFun t) 0 := by
        have h3 := (((hasDerivAt_id (0 : ℝ)).const_sub 1).smul_const (K.toFun t)).add
          ((hasDerivAt_id (0 : ℝ)).smul_const (L t))
        exact h3.congr_deriv (by module)
      exact ((h1.hasDerivAt.const_smul (1 - s)).add (h2.const_smul s)).deriv
    apply Vassiliev.linearIndependent_of_tripleProduct_ne_zero
    set V := deriv (fun a => F (Function.update 0 j a) (K.branch j true)) 0 -
      deriv (fun a => F (Function.update 0 j a) (K.branch j false)) 0
    have hV : 0 < tripleProduct (deriv K.toFun (K.branch j true))
        (deriv K.toFun (K.branch j false)) V := by
      have := hF.2.2.2.2.2 0 j rfl
      rwa [show F 0 = K.toFun from funext hF.2.1] at this
    have he : deriv (fun x => P (x, s, K.branch j true)) 0 -
        deriv (fun x => P (x, s, K.branch j false)) 0 =
        ((1 - s) * SingularLongKnot.corner ε j) • V +
          s • (L (K.branch j true) - L (K.branch j false)) := by
      rw [hder, hder, hbr, mul_smul (1 - s), ← hF.deriv_sub_branch (SingularLongKnot.corner ε) j]
      module
    have hL : tripleProduct (deriv K.toFun (K.branch j true)) (deriv K.toFun (K.branch j false))
        (L (K.branch j true) - L (K.branch j false)) =
        planeDet (vertProj (deriv K.toFun (K.branch j true)))
          (vertProj (deriv K.toFun (K.branch j false))) *
          (L (K.branch j true) 2 - L (K.branch j false) 2) := by
      have h1 : vertProj (L (K.branch j true)) = vertProj (L (K.branch j false)) := by
        rw [h.1, h.1, hbr]
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h1
      have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h1
      simp only [vertProj, Matrix.cons_val] at h2 h3
      simp only [Vassiliev.tripleProduct_eq, planeDet, vertProj, PiLp.sub_apply, Matrix.cons_val,
        h2, h3]
      ring
    have hc : SingularLongKnot.corner ε j * SingularLongKnot.corner ε j = 1 := by
      cases h1 : ε j <;> simp [SingularLongKnot.corner, h1]
    have hsign : 0 < SingularLongKnot.corner ε j *
        (planeDet (vertProj (deriv K.toFun (K.branch j true)))
          (vertProj (deriv K.toFun (K.branch j false))) *
          (L (K.branch j true) 2 - L (K.branch j false) 2)) := by
      have h1 := (h.2.1 j).2
      have h2 := hε j
      have h3 := hd j
      rcases lt_or_gt_of_ne h3 with h4 | h4
      · have h5 := h4.not_gt
        cases h6 : ε j <;> cases h7 : σ j <;> simp only [h6, h7, SingularLongKnot.corner] at * <;>
          simp at * <;> first | (exfalso; linarith) | nlinarith
      · cases h6 : ε j <;> cases h7 : σ j <;> simp only [h6, h7, SingularLongKnot.corner] at * <;>
          simp at * <;> first | (exfalso; linarith) | nlinarith
    rw [he, Vassiliev.tripleProduct_add_right, Vassiliev.tripleProduct_smul_right,
      Vassiliev.tripleProduct_smul_right, hL]
    intro h1
    have h2 : 0 < (1 - s) * tripleProduct (deriv K.toFun (K.branch j true))
        (deriv K.toFun (K.branch j false)) V + s * (SingularLongKnot.corner ε j *
        (planeDet (vertProj (deriv K.toFun (K.branch j true)))
          (vertProj (deriv K.toFun (K.branch j false))) *
          (L (K.branch j true) 2 - L (K.branch j false) 2))) := by
      rcases eq_or_lt_of_le hs.2 with rfl | hs1
      · simpa using hsign
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 hs1) hV) (mul_nonneg hs.1 hsign.le)
    refine h2.ne' ?_
    linear_combination SingularLongKnot.corner ε j * h1 - (1 - s) * tripleProduct
      (deriv K.toFun (K.branch j true)) (deriv K.toFun (K.branch j false)) V * hc
  obtain ⟨δ, ⟨hgood, hδ1⟩, hδ⟩ := (((K.eventually_embedded hP ⟨_, hline⟩ h0 hw).and
    (eventually_le_nhds (zero_lt_one' ℝ))).filter_mono nhdsWithin_le_nhds |>.and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hc : ∀ j, SingularLongKnot.corner ε j ≠ 0 := fun j => by
    cases h : ε j <;> simp [SingularLongKnot.corner, h]
  have hst : ∀ x, Real.smoothTransition x ∈ Icc (0 : ℝ) 1 := fun x =>
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  let M (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : LongKnot :=
    { toFun := fun t => P (δ, s, t)
      contDiff' := hP.comp (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
      deriv_ne_zero' := (hgood (ne_of_gt hδ) s hs).2
      injective' := (hgood (ne_of_gt hδ) s hs).1
      eq_line' := ⟨_, hline δ s⟩ }
  have h1 : (T ε).Isotopic (hF.knot (δ • SingularLongKnot.corner ε)
      fun j => mul_ne_zero (ne_of_gt hδ) (hc j)) := by
    rw [show T ε = hF.knot (SingularLongKnot.corner ε) hc from LongKnot.ext fun t => hTF ε t]
    exact hF.isotopic_smul hc hδ
  have h2 : (hF.knot (δ • SingularLongKnot.corner ε)
      fun j => mul_ne_zero (ne_of_gt hδ) (hc j)).Isotopic (M 1 (right_mem_Icc.2 zero_le_one)) :=
    ⟨fun x => M _ (hst x), hP.comp (contDiff_const.prodMk
        ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)),
      ⟨_, fun x t ht => hline δ _ t ht⟩,
      LongKnot.ext fun t => by
        simp [M, P, SingularLongKnot.IsUnfolding.knot, Real.smoothTransition.zero],
      LongKnot.ext fun t => by simp [M, Real.smoothTransition.one]⟩
  have hM (t : ℝ) : M 1 (right_mem_Icc.2 zero_le_one) t = between K.toFun L δ t := by
    simp [M, P]
  have h3 : (M 1 (right_mem_Icc.2 zero_le_one)).Isotopic L := by
    refine isotopic_of_isCrossing (fun t => ?_)
      (fun t => by rw [vertProj_deriv h.1]; exact hK t) fun s t hst => ⟨?_, ?_⟩
    · rw [hM, vertProj_between fun t => (h.1 t).symm]
    · rw [hM, hM, vertProj_between fun t => (h.1 t).symm, vertProj_between fun t => (h.1 t).symm,
        hst.1]
    · rw [hM, hM]
      simp only [between, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have h4 : K.toFun t 2 ≤ K.toFun s 2 := by
        rcases (isCrossing_iff h).1 hst with h5 | ⟨j, rfl, rfl⟩
        · exact h5.2.le
        · rw [(K.eq_iff' (K.branch j !(σ j)) (K.branch j (σ j))).2
            (Or.inr ⟨j, !(σ j), rfl, by rw [Bool.not_not]⟩)]
      exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 hδ1))
        (mul_lt_mul_of_pos_left hst.2 hδ)
  exact LongKnot.Isotopic.trans (LongKnot.Isotopic.trans h1 h2) h3

end Published.Diagram.CrossingResolutionSanity
