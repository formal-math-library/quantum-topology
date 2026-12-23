import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorBoundary
import Canon.Other.Proofs.Lemmas.StableHomotopy.EquatorHomotopy

/-!
# The sphere over the equator, lifted to the model of the equator

Over a point of the equator the frame coordinates of the sphere's vector vanish at `s = n - 1`, so
the rotation to its direction can be chosen in the group of the other coordinates. This lifts the
sphere over the equator to the model of the equator; contracting `s` there gives the collapse of
the spheres orthogonal to `s`, with the last two coordinates exchanged.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory OnePoint Topology Matrix

variable {κ : Type} [Fintype κ] {k : ℕ}

omit [Fintype κ] in
theorem equatorShear_chart_inl (v : UnitVector k) (a : ℝ) (w : Ambient κ k) (i : κ) :
    equatorShear v ((splitFirst k).symm (a, w)) (Sum.inl i) = w (Sum.inl i) := rfl

omit [Fintype κ] in
theorem equatorShear_chart_inr (v : UnitVector k) (a : ℝ) (w : Ambient κ k) (i : Fin (1 + k)) :
    equatorShear v ((splitFirst k).symm (a, w)) (Sum.inr i) =
      if h : (i : ℕ) < k then
        w (Sum.inr ⟨i, h⟩) + (a - (w ∘ Sum.inr) ⬝ᵥ v.1) * v.1 ⟨i, h⟩
      else (w ∘ Sum.inr) ⬝ᵥ v.1 := by
  simp only [equatorShear, splitFirst, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
    Sum.elim_comp_inl, Sum.elim_comp_inr, Sum.elim_inr, Fin.tail_cons, Fin.cons_zero]
  by_cases h : (i : ℕ) < k
  · rw [dif_pos h, show Fin.cast (Nat.add_comm 1 k) i = (⟨i, h⟩ : Fin k).castSucc from rfl,
      Fin.snoc_castSucc]
    rfl
  · rw [dif_neg h, show Fin.cast (Nat.add_comm 1 k) i = Fin.last k from
      Fin.ext (by simp; omega), Fin.snoc_last]

/-- The value of a twisted loop at the middle is its value at the chart's origin. -/
theorem twistEval_apply (X : BorelSpectrum TwoGroup) (j : ℕ) (p : (twistLoop X).V.space j) :
    (twistEval X).hom.app j p =
      (show Path (X.V.base j) (X.V.base j) from p) (intervalChart 0) := by
  refine congrArg (fun t => (show Path (X.V.base j) (X.V.base j) from p) t) (Subtype.ext ?_)
  have h : unitInterval.symm (intervalChart 0) = intervalChart 0 := by
    rw [← intervalChart_neg, neg_zero]
  have h' := congrArg Subtype.val h
  simp only [unitInterval.coe_symm_eq] at h'
  show (1 / 2 : ℝ) = _
  linarith

section

variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : ThomDatum ι} (S : D.SphereFibration) {q : ℕ}

include S in
/-- The normal coordinates over the sphere commute with the suspension. -/
theorem collapseVector_suspendVector (e : UniversalSpace D.K) (f : Frame ι q) (t : unitInterval)
    (x : OnePoint (Ambient ι q)) :
    collapseVector (f.raise, suspendVector q (t, x)) =
      suspendVector (q + 1) (t, collapseVector (f, x)) := by
  have h := S.sphereMap.comm (q + 1) t
    (Quotient.mk _ (e, f, x) : Quotient (S.sphereSetoid q))
  rcases Quotient.exact h with ⟨h1, h2⟩ | ⟨g, -, hg⟩
  · exact h1.trans h2.symm
  · exact congrArg (fun p : D.Point (q + 1 + 1) => p.1.2.2) hg

theorem auxFrame_standard {r : ℕ} (M : Matrix (Fin r) (Fin q) ℝ) (h : Mᵀ * M = 1) :
    auxFrame M h (Frame.standard ι q) = Frame.standard ι r := by
  refine Subtype.ext (funext fun i => funext fun a => ?_)
  rcases a with a | a
  · rfl
  · exact congrFun (Matrix.mulVec_zero M) a

theorem Frame.append_standard (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) :
    (Frame.standard ι q).append = Frame.standard ι (q + 1) := by
  refine Subtype.ext (funext fun i => funext fun a => ?_)
  rcases a with a | a
  · rfl
  · induction a using Fin.lastCases <;> simp [Frame.append, Frame.standard]

theorem frameCoord_standard (x : Ambient ι q) (i : ι) :
    frameCoord (Frame.standard ι q) x i = x (Sum.inl i) := by
  simp [frameCoord, Frame.standard, Fintype.sum_sum_type]

theorem perp_standard (x : Ambient ι q) :
    perp (Frame.standard ι q) x = Sum.elim (0 : ι → ℝ) (x ∘ Sum.inr) := by
  funext a
  simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    frameCoord_standard]
  rcases a with a | a <;> simp [Frame.standard]

end

theorem frameRadius_equatorShear [DecidableEq κ] (v : UnitVector k) (a : ℝ) (w : Ambient κ k) :
    frameRadius (Frame.standard κ (1 + k)) (equatorShear v ((splitFirst k).symm (a, w))) =
      frameRadius (Frame.standard κ k) w := by
  simp [frameRadius, frameCoord_standard, equatorShear_chart_inl]

namespace StableSymmetryType

variable {P : StableSymmetryType} {n : ℕ}

namespace Splitting

variable (hn : 0 < n) (σ : P.Splitting (n - 1) n (disjoint_last_auxiliary hn))

/-- The vector of the sphere over a point of the equator, at the middle of its loop. -/
abbrev equatorMiddle {k : ℕ} (q : UnitVector k × OnePoint (Ambient (equatorCoords n) k)) :
    (P.sphereDatum n).SpherePoint k :=
  σ.equatorSpherePoint hn (q, intervalChart 0)

theorem coord_equatorMiddle {k : ℕ} (v : UnitVector k) (w : Ambient (equatorCoords n) k) :
    (σ.equatorMiddle hn (v, (w : OnePoint _))).2.2 =
      ((σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (0, w))) :
        Ambient (sphereCoords n) k) : OnePoint _) := by
  simp only [equatorMiddle, equatorSpherePoint, equatorLoopPoint, suspendVector_chart,
    OnePoint.map_some]
  rfl

/-- The ambient vector at the middle, coordinate by coordinate. -/
theorem equatorReindex_shear_inl {k : ℕ} (v : UnitVector k) (a : ℝ)
    (w : Ambient (equatorCoords n) k) (i : equatorCoords n) :
    σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (a, w)))
      (Sum.inl (coordIncl ((sphereCoords n).erase_subset (n - 1)) i)) = w (Sum.inl i) :=
  σ.equatorReindex_ambientFun hn (equatorShear v ((splitFirst k).symm (a, w))) (Sum.inl i)

theorem equatorReindex_shear_axis {k : ℕ} (v : UnitVector k) (a : ℝ)
    (w : Ambient (equatorCoords n) k) :
    σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (a, w)))
      (Sum.inl (equatorAxis hn)) = (w ∘ Sum.inr) ⬝ᵥ v.1 := by
  have e := σ.equatorReindex_ambientFun hn (equatorShear v ((splitFirst k).symm (a, w)))
    (Sum.inr ⟨k, by omega⟩)
  rw [equatorShear_chart_inr, dif_neg (lt_irrefl k)] at e
  simpa [ThomDatum.Contraction.ambientFun] using e

theorem equatorReindex_shear_inr {k : ℕ} (v : UnitVector k) (a : ℝ)
    (w : Ambient (equatorCoords n) k) (i : Fin k) :
    σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (a, w))) (Sum.inr i) =
      w (Sum.inr i) + (a - (w ∘ Sum.inr) ⬝ᵥ v.1) * v.1 i := by
  have e := σ.equatorReindex_ambientFun hn (equatorShear v ((splitFirst k).symm (a, w)))
    (Sum.inr ⟨i, by omega⟩)
  rw [equatorShear_chart_inr, dif_pos i.2] at e
  simpa [ThomDatum.Contraction.ambientFun] using e

/-- The coordinates of the middle vector on the frame: those of the vector at the coordinates of
the equator, none at the axis. -/
theorem frameCoord_equatorMiddle {k : ℕ} (v : UnitVector k) (w : Ambient (equatorCoords n) k)
    (j : sphereCoords n) :
    frameCoord (lineFrame (equatorAxis hn) v)
      (σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (0, w)))) j =
      if h : j = equatorAxis hn then 0
      else w (Sum.inl ⟨j, Finset.mem_erase.2 ⟨fun e => h (Subtype.ext e), j.2⟩⟩) := by
  by_cases h : j = equatorAxis hn
  · rw [dif_pos h]
    have hv : ∑ i, v.1 i * v.1 i = 1 := v.2
    simp only [frameCoord, lineFrame, if_pos h, Fintype.sum_sum_type, Sum.elim_inl,
      Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      σ.equatorReindex_shear_inr hn]
    simp only [mul_add, zero_sub, Finset.sum_add_distrib, mul_left_comm (v.1 _), ← Finset.mul_sum,
      hv, mul_one]
    simp [dotProduct, mul_comm]
  · rw [dif_neg h]
    simp [frameCoord, lineFrame, if_neg h, Pi.single_apply]
    exact σ.equatorReindex_shear_inl hn v 0 w ⟨j, _⟩

theorem frameRadius_equatorMiddle {k : ℕ} (v : UnitVector k) (w : Ambient (equatorCoords n) k)
    (a : ℝ) :
    frameRadius (lineFrame (equatorAxis hn) v)
        (σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (0, w)))) =
      frameRadius (Frame.standard (equatorCoords n) (1 + k))
        (equatorShear v ((splitFirst k).symm (a, w))) := by
  refine congrArg Real.sqrt ?_
  simp only [frameCoord_standard, equatorShear_chart_inl]
  refine (Fintype.sum_of_injective (coordIncl ((sphereCoords n).erase_subset (n - 1)))
    (Function.Embedding.injective _) _ _ (fun j hj => ?_) fun i => ?_).symm
  · rw [σ.frameCoord_equatorMiddle hn, dif_pos]
    · norm_num
    · by_contra h
      exact hj ⟨⟨j, Finset.mem_erase.2 ⟨fun e => h (Subtype.ext e), j.2⟩⟩, Subtype.ext rfl⟩
  · rw [σ.frameCoord_equatorMiddle hn,
      dif_neg fun e => (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val e)]
    rfl

variable (h₁ : n = 1 → P.HasTimeReversal)

/-- A rotation of the equator's coordinates, as one of the sphere's. -/
def equatorElement (g : (P.equatorFibration hn h₁).group) : (P.sphereFibration n hn).group :=
  ⟨σ.prodHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1) (g.1, 1),
    σ.sign_prodHom _ _ _⟩

theorem rotated_equatorElement {k : ℕ} {v : UnitVector k}
    {y : OnePoint (Ambient (equatorCoords n) k)} {g : (P.equatorFibration hn h₁).group}
    (hg : (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, y), g)) :
    (P.sphereFibration n hn).Rotated
      (σ.equatorMiddle hn (v, y), σ.equatorElement hn h₁ g) := by
  intro x hx j
  induction y using OnePoint.rec with
  | infty =>
    have e : equatorLoopPoint ((v, (∞ : OnePoint (Ambient (equatorCoords n) k))), intervalChart 0) =
        ∞ := equatorLoopPoint_collapse v ∞ _ (.inr (.inr rfl))
    simp only [equatorMiddle, equatorSpherePoint, e] at hx
    exact absurd hx.symm (coe_ne_infty x)
  | coe w =>
    obtain rfl := OnePoint.coe_injective ((σ.coord_equatorMiddle hn v w).symm.trans hx)
    obtain ⟨h1, h2⟩ := σ.extendsMatrix_boundary (disjoint_stageCoords n 1)
      (last_mem_stageCoords hn 1) ((g : P.pullback (equatorCoords n)), 1) rfl
    have ec : (P.sphereFibration n hn).last =
        coordIncl ((sphereCoords n).erase_subset (n - 1)) (equatorNormal n) := Subtype.ext rfl
    show frameRadius (lineFrame (equatorAxis hn) v) _ *
        (P.extendedRho _ n (disjoint_stageCoords n 1) (σ.prodHom (disjoint_stageCoords n 1)
          (last_mem_stageCoords hn 1) (g.1, 1))).1 (P.sphereFibration n hn).last j =
      frameCoord (lineFrame (equatorAxis hn) v) _ j
    rw [σ.frameCoord_equatorMiddle hn, σ.frameRadius_equatorMiddle hn v w 0,
      frameRadius_equatorShear v 0 w, ec]
    rcases coord_cases (S := sphereCoords n) (s := n - 1) j with hj | ⟨i, rfl⟩
    · have hj' : j = equatorAxis hn := Subtype.ext hj
      rw [dif_pos hj', h2 _ _ (Or.inr fun ⟨i, hi⟩ => (Finset.mem_erase.1 i.2).1
        ((congrArg Subtype.val hi).trans hj)), if_neg, mul_zero]
      exact fun e => (Finset.mem_erase.1 (equatorNormal n).2).1
        ((congrArg Subtype.val e).trans hj)
    · rw [dif_neg fun e => (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val e), h1]
      refine (hg w rfl i).trans ?_
      exact frameCoord_standard w i

/-- The point of the equator's model over a point of the equator, for a rotation to the direction
of its vector. -/
def equatorLiftPoint {k : ℕ} (p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
    (P.equatorFibration hn h₁).group) : (σ.equatorDatum hn).Point (k + 1) :=
  ⟨(((p.2.1, 1) : (σ.equatorDatum hn).K) •
      UniversalSpace.map (MonoidHom.inr (P.pullback (equatorCoords n)) ℤˣ) (signJoin p.1.1),
    (σ.equatorDatum hn).ρ (p.2.1, 1) • (lineFrame (equatorAxis hn) p.1.1).append,
    collapseVector (lineFrame (equatorAxis hn) p.1.1, (σ.equatorMiddle hn p.1).2.2)),
    ((P.sphereFibration n hn).rotatedPoint
      (σ.equatorMiddle hn p.1, σ.equatorElement hn h₁ p.2)).2⟩

theorem point_equatorLiftPoint {k : ℕ}
    (p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
      (P.equatorFibration hn h₁).group) :
    (σ.equatorDatumMap hn).point (σ.equatorLiftPoint hn h₁ p) =
      (P.sphereFibration n hn).rotatedPoint
        (σ.equatorMiddle hn p.1, σ.equatorElement hn h₁ p.2) := by
  refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_))
  · refine (UniversalSpace.map_smul (σ.equatorDatumMap hn).hom _ _).trans (congrArg (_ • ·) ?_)
    refine (UniversalSpace.map_map _ _ _).trans (congrArg (fun f => UniversalSpace.map f _) ?_)
    funext e
    simp [prodHom]
  · refine Subtype.ext (funext fun a => ?_)
    show (Frame.complete (Function.Embedding.refl _) _).1 a = _
    simp only [Frame.complete, Function.Embedding.coe_refl]
    refine (Function.injective_id.extend_apply _ _ a).trans ?_
    funext b
    rcases b with b | b
    · exact Function.injective_id.extend_apply _ _ b
    · rfl
  · show OnePoint.map (pushVector (Function.Embedding.refl _)) _ = _
    have e : (pushVector (Function.Embedding.refl (sphereCoords n)) :
        Ambient (sphereCoords n) (k + 1) → _) = id := by
      funext u b
      rcases b with b | b
      · exact Function.injective_id.extend_apply _ _ b
      · rfl
    rw [e]
    exact congrFun Option.map_id _

theorem equatorLiftPoint_rel {k : ℕ} {q : UnitVector k × OnePoint (Ambient (equatorCoords n) k)}
    {g g' : (P.equatorFibration hn h₁).group}
    (hg : (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, q.2), g))
    (hg' : (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, q.2), g')) :
    ((σ.equatorDatum hn).thomSetoid (k + 1)).r (σ.equatorLiftPoint hn h₁ (q, g))
      (σ.equatorLiftPoint hn h₁ (q, g')) := by
  rcases (P.sphereFibration n hn).rotatedPoint_rel_self (σ.rotated_equatorElement hn h₁ hg)
    (σ.rotated_equatorElement hn h₁ hg') with h | ⟨m, hm, h⟩
  · exact Or.inl h
  · by_cases hv : collapseVector (lineFrame (equatorAxis hn) q.1, (σ.equatorMiddle hn q).2.2) = ∞
    · exact Or.inl ⟨hv, hv⟩
    refine Or.inr ⟨((g'.1 * g.1⁻¹, 1) : P.pullback (equatorCoords n) × ℤˣ), ?_, ?_⟩
    · rw [σ.mem_equatorDatum_iff hn]
      obtain ⟨v, y⟩ := q
      induction y using OnePoint.rec with
      | infty =>
        exact absurd (congrArg (fun y => collapseVector (lineFrame (equatorAxis hn) v, y))
          (show (σ.equatorMiddle hn (v, ∞)).2.2 = ∞ by
            simp only [equatorMiddle, equatorSpherePoint,
              equatorLoopPoint_collapse v (∞ : OnePoint (Ambient (equatorCoords n) k)) _
                (.inr (.inr rfl))]
            rfl)) hv
      | coe w =>
        by_cases hr : frameRadius (Frame.standard (equatorCoords n) k) w = 0
        · refine absurd ?_ hv
          rw [σ.coord_equatorMiddle hn, collapseVector_coe, σ.frameRadius_equatorMiddle hn v w 0,
            frameRadius_equatorShear v 0 w, hr]
          exact appendVector_collapse k _ _ (.inl (Set.projIcc_of_le_left _ (by norm_num)))
        intro j
        have e1 : ∀ i, (P.pullbackRho _ g'.1).1 (equatorNormal n) i =
            (P.pullbackRho _ g.1).1 (equatorNormal n) i := fun i =>
          mul_left_cancel₀ hr ((hg' w rfl i).trans (hg w rfl i).symm)
        have h1 : (P.pullbackRho _ g.1 * (P.pullbackRho _ g.1)⁻¹).1 (equatorNormal n) j =
            if equatorNormal n = j then 1 else 0 := by
          rw [mul_inv_cancel]
          simp [Matrix.one_apply]
        simp only [map_mul, map_inv, Submonoid.coe_mul, Matrix.mul_apply] at h1 ⊢
        exact (Finset.sum_congr rfl fun i _ => by rw [e1]).trans h1
    · have ek : ((g'.1 * g.1⁻¹, 1) : (σ.equatorDatum hn).K) * (g.1, 1) = (g'.1, 1) :=
        Prod.ext (inv_mul_cancel_right _ _) (one_mul _)
      refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ rfl))
      · refine (mul_smul _ _ _).symm.trans ?_
        rw [ek]
        rfl
      · refine (mul_smul _ _ _).symm.trans ?_
        rw [← map_mul, ek]
        rfl

/-- The class of the lift. -/
def equatorLiftClass {k : ℕ} (q : UnitVector k × OnePoint (Ambient (equatorCoords n) k)) :
    (σ.equatorDatum hn).ThomSpace (k + 1) :=
  Quotient.mk _ (σ.equatorLiftPoint hn h₁ (q, ((P.equatorFibration hn h₁).exists_rotated
    (UniversalSpace.point, Frame.standard (equatorCoords n) k, q.2)).choose))

theorem equatorLiftClass_eq {k : ℕ} {q : UnitVector k × OnePoint (Ambient (equatorCoords n) k)}
    {g : (P.equatorFibration hn h₁).group}
    (hg : (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, q.2), g)) :
    σ.equatorLiftClass hn h₁ q = Quotient.mk _ (σ.equatorLiftPoint hn h₁ (q, g)) :=
  Quotient.sound (σ.equatorLiftPoint_rel hn h₁ ((P.equatorFibration hn h₁).exists_rotated
    (UniversalSpace.point, Frame.standard (equatorCoords n) k, q.2)).choose_spec hg)

theorem continuous_equatorLiftPoint {k : ℕ} :
    Continuous (σ.equatorLiftPoint hn h₁ (k := k)) := by
  have hv : Continuous fun p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
      (P.equatorFibration hn h₁).group => p.1.1 := continuous_fst.comp continuous_fst
  have hg : Continuous fun p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
      (P.equatorFibration hn h₁).group => ((p.2.1, 1) : (σ.equatorDatum hn).K) :=
    (continuous_subtype_val.comp continuous_snd).prodMk continuous_const
  have hf : Continuous fun p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
      (P.equatorFibration hn h₁).group => lineFrame (equatorAxis hn) p.1.1 :=
    (continuous_lineFrame _).comp hv
  refine Continuous.subtype_mk ?_ _
  refine ((hg.smul ((UniversalSpace.continuous_map continuous_of_discreteTopology).comp
    (continuous_signJoin.comp hv)))).prodMk (Continuous.prodMk ?_ ?_)
  · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun a => ?_) _
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact continuous_finsetSum _ fun l _ =>
      ((ThomDatum.SphereFibration.continuous_coord_ρ (D := σ.equatorDatum hn) i l).comp hg).mul
        ((Frame.continuous_coord l a).comp (Frame.continuous_append.comp hf))
  · exact continuous_collapseVector.comp (hf.prodMk
      (continuous_snd.comp (continuous_snd.comp ((σ.continuous_equatorSpherePoint hn).comp
        (continuous_fst.prodMk continuous_const)))))

theorem continuous_equatorLiftClass {k : ℕ} :
    Continuous (σ.equatorLiftClass hn h₁ (k := k)) := by
  have : CompactSpace (P.equatorFibration hn h₁).group :=
    isCompact_iff_compactSpace.1 isClosed_univ.isCompact
  let Z := {p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
    (P.equatorFibration hn h₁).group | (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, p.1.2), p.2)}
  have hZ : IsClosed Z := (P.equatorFibration hn h₁).isClosed_rotated.preimage
    (f := fun p : (UnitVector k × OnePoint (Ambient (equatorCoords n) k)) ×
        (P.equatorFibration hn h₁).group =>
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, p.1.2), p.2))
    ((continuous_const.prodMk (continuous_const.prodMk
      (continuous_snd.comp continuous_fst))).prodMk continuous_snd)
  let π : Z → UnitVector k × OnePoint (Ambient (equatorCoords n) k) := fun p => p.1.1
  have hπ : IsQuotientMap π := by
    refine IsClosedMap.isQuotientMap ?_ (continuous_fst.comp continuous_subtype_val)
      fun q => ⟨⟨(q, _), ((P.equatorFibration hn h₁).exists_rotated
        (UniversalSpace.point, Frame.standard (equatorCoords n) k, q.2)).choose_spec⟩, rfl⟩
    exact isClosedMap_fst_of_compactSpace.comp hZ.isClosedEmbedding_subtypeVal.isClosedMap
  refine hπ.continuous_iff.2 ?_
  have e : σ.equatorLiftClass hn h₁ ∘ π =
      fun p : Z => Quotient.mk _ (σ.equatorLiftPoint hn h₁ p.1) :=
    funext fun p => σ.equatorLiftClass_eq hn h₁ p.2
  exact e ▸ continuous_quotient_mk'.comp
    ((σ.continuous_equatorLiftPoint hn h₁).comp continuous_subtype_val)

theorem equatorLiftClass_infty {k : ℕ} (v : UnitVector k) :
    σ.equatorLiftClass hn h₁ (v, (∞ : OnePoint (Ambient (equatorCoords n) k))) =
      (σ.equatorDatum hn).basePoint (k + 1) :=
  Quotient.sound (Or.inl ⟨by
    show collapseVector (_, (σ.equatorMiddle hn (v, ∞)).2.2) = ∞
    rw [show (σ.equatorMiddle hn (v, (∞ : OnePoint (Ambient (equatorCoords n) k)))).2.2 = ∞ by
      simp only [equatorMiddle, equatorSpherePoint,
        equatorLoopPoint_collapse v (∞ : OnePoint (Ambient (equatorCoords n) k)) _
          (.inr (.inr rfl))]
      rfl]
    rfl, rfl⟩)

theorem rotated_suspend {k : ℕ} (t : unitInterval) {y : OnePoint (Ambient (equatorCoords n) k)}
    {g : (P.equatorFibration hn h₁).group}
    (hg : (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, y), g)) :
    (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) (k + 1),
        suspendVector k (t, y)), g) := by
  intro x hx j
  induction y using OnePoint.rec with
  | infty =>
    simp only [suspendVector_collapse k t ∞ (.inr (.inr rfl))] at hx
    exact absurd hx.symm (coe_ne_infty x)
  | coe w =>
    rcases intervalChart_cases t with rfl | rfl | ⟨a, rfl⟩
    · simp only [suspendVector_collapse k 0 _ (.inl rfl)] at hx
      exact absurd hx.symm (coe_ne_infty x)
    · simp only [suspendVector_collapse k 1 _ (.inr (.inl rfl))] at hx
      exact absurd hx.symm (coe_ne_infty x)
    · simp only [suspendVector_chart] at hx
      obtain rfl := OnePoint.coe_injective hx
      have := hg w rfl j
      simpa [frameRadius, frameCoord_standard, splitFirst] using this

theorem onePointCongr_equatorReindex_suspendVector {k : ℕ} (t : unitInterval)
    (y : OnePoint (Ambient (equatorCoords n) (1 + k))) :
    (σ.equatorReindex hn (k + 1)).onePointCongr (suspendVector (1 + k) (t, y)) =
      suspendVector k (t, (σ.equatorReindex hn k).onePointCongr y) :=
  map_suspendVector (g := σ.equatorReindex hn k) (g' := σ.equatorReindex hn (k + 1))
    (σ.equatorReindex_splitFirst hn) t y

theorem equatorLiftClass_suspend {k : ℕ} (t : unitInterval) (v : UnitVector k)
    (y : OnePoint (Ambient (equatorCoords n) k)) :
    σ.equatorLiftClass hn h₁ (v.raise, suspendVector k (t, y)) =
      (σ.equatorDatum hn).suspendClass (t, σ.equatorLiftClass hn h₁ (v, y)) := by
  obtain ⟨g, hg⟩ := (P.equatorFibration hn h₁).exists_rotated
    (UniversalSpace.point, Frame.standard (equatorCoords n) k, y)
  rw [σ.equatorLiftClass_eq hn h₁ (q := (v, y)) hg,
    σ.equatorLiftClass_eq hn h₁ (q := (v.raise, suspendVector k (t, y)))
      (rotated_suspend hn h₁ t hg)]
  refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · exact congrArg (fun J => ((g.1, 1) : (σ.equatorDatum hn).K) • UniversalSpace.map _ J)
      (signJoin_raise v)
  · show _ • (lineFrame _ v.raise).append = (_ • (lineFrame _ v).append).raise
    rw [lineFrame_raise, Frame.append_raise, Frame.raise_smul]
  · show collapseVector (lineFrame _ v.raise, (σ.equatorReindex hn (k + 1)).onePointCongr _) =
      suspendVector (k + 1) (t, collapseVector (lineFrame _ v, _))
    rw [lineFrame_raise, equatorLoopPoint_raise, σ.onePointCongr_equatorReindex_suspendVector hn]
    exact collapseVector_suspendVector (P.sphereFibration n hn)
      (σ.equatorMiddle hn (v, y)).1 _ t _

theorem rotated_flip {k : ℕ} (v : UnitVector k) {y : OnePoint (Ambient (equatorCoords n) k)}
    {g : (P.equatorFibration hn h₁).group}
    (hg : (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k, y), g)) :
    (P.equatorFibration hn h₁).Rotated
      ((UniversalSpace.point, Frame.standard (equatorCoords n) k,
        OnePoint.map (equatorReflect v) y), g) := by
  intro x hx j
  induction y using OnePoint.rec with
  | infty => exact absurd hx.symm (coe_ne_infty x)
  | coe w =>
    obtain rfl := OnePoint.coe_injective hx
    have := hg w rfl j
    simpa [frameRadius, frameCoord_standard, equatorReflect] using this

theorem equatorLiftClass_flip {k : ℕ} (v : UnitVector k)
    (y : OnePoint (Ambient (equatorCoords n) k)) :
    σ.equatorLiftClass hn h₁ (v.negate, OnePoint.map (equatorReflect v) y) =
      ((σ.equatorDatum hn).centralHom (σ.equatorReflection hn (Multiplicative.ofAdd 1))
        (σ.commute_equatorReflection hn _)).app (k + 1) (σ.equatorLiftClass hn h₁ (v, y)) := by
  obtain ⟨g, hg⟩ := (P.equatorFibration hn h₁).exists_rotated
    (UniversalSpace.point, Frame.standard (equatorCoords n) k, y)
  rw [σ.equatorLiftClass_eq hn h₁ (q := (v, y)) hg,
    σ.equatorLiftClass_eq hn h₁ (q := (v.negate, OnePoint.map (equatorReflect v) y))
      (rotated_flip hn h₁ v hg)]
  have hr : σ.equatorReflection hn (Multiplicative.ofAdd 1) =
      ((1, -1) : (σ.equatorDatum hn).K) := by
    have h : twoToSign (Multiplicative.ofAdd 1) = -1 :=
      (Int.units_eq_one_or _).resolve_left fun e => by
        simp [twoToSign_eq_one_iff] at e
    exact Prod.ext rfl h
  refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · show _ • UniversalSpace.map _ (signJoin v.negate) = _
    rw [signJoin_negate, UniversalSpace.map_smul, hr]
    have hc : ((g.1, 1) : (σ.equatorDatum hn).K) * (1, -1) = (1, -1) * (g.1, 1) :=
      Prod.ext ((mul_one _).trans (one_mul _).symm) (mul_comm _ _)
    exact (smul_smul _ _ _).trans ((congrArg (· • _) hc).trans (smul_smul _ _ _).symm)
  · show _ • (lineFrame _ v.negate).append = _
    have hA : ((σ.equatorDatum hn).ρ (σ.equatorReflection hn (Multiplicative.ofAdd 1))).1 =
        Matrix.diagonal fun i => if i = equatorAxis hn then -1 else 1 := by
      rw [hr]
      show (P.extendedRho _ n (disjoint_stageCoords n 1)
        (σ.prodHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1) (1, -1))).1 = _
      rw [show σ.prodHom (disjoint_stageCoords n 1) (last_mem_stageCoords hn 1) (1, -1) =
        σ.signHom (last_mem_stageCoords hn 1) (-1) by simp [prodHom], σ.coe_extendedRho_signHom]
      congr 1
      funext i
      simp [Subtype.ext_iff]
    rw [← smul_lineFrame hA v, Frame.append_smul, ← mul_smul, ← map_mul,
      ← (σ.commute_equatorReflection hn (Multiplicative.ofAdd 1) (g.1, 1)).eq, map_mul, mul_smul]
    rfl
  · show collapseVector (lineFrame _ v.negate, (σ.equatorReindex hn k).onePointCongr _) = _
    rw [equatorLoopPoint_negate, ← intervalChart_neg, neg_zero]
    have hA := smul_lineFrame (s := equatorAxis hn)
      (A := ⟨Matrix.diagonal fun i => if i = equatorAxis hn then -1 else 1,
        (Matrix.mem_orthogonalGroup_iff _ ℝ).2 (by
          rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
          congr 1
          funext i
          split_ifs <;> norm_num)⟩) rfl v
    rw [← hA]
    exact ThomDatum.SphereFibration.collapseVector_smul _ (lineFrame (equatorAxis hn) v, _)

/-- The lift in each level. -/
def equatorLiftLevel : ∀ j, C(EquatorSpace (equatorCoords n) j, (σ.equatorModel hn).V.space j)
  | 0 => ContinuousMap.const _ ((σ.equatorModel hn).V.base 0)
  | k + 1 => ⟨collapseLift (σ.equatorLiftClass hn h₁) ((σ.equatorDatum hn).basePoint (k + 1)),
      continuous_collapseLift (σ.continuous_equatorLiftClass hn h₁)
        (σ.equatorLiftClass_infty hn h₁)⟩

/-- The lift, as a map of spectra. -/
def equatorLiftHom : (equatorSpectrum (equatorCoords n)).V ⟶ (σ.equatorModel hn).V where
  app := σ.equatorLiftLevel hn h₁
  map_base j := by rcases j with _ | k <;> rfl
  comm j t := by
    rcases j with _ | k
    · intro _
      exact ((σ.equatorModel hn).V.structureMap_collapse 0 t _ (.inr (.inr rfl))).symm
    · intro p
      induction (p : OnePoint (EquatorPoint (equatorCoords n) k)) using OnePoint.rec with
      | infty =>
        exact ((σ.equatorModel hn).V.structureMap_collapse (k + 1) t _ (.inr (.inr rfl))).symm
      | coe x =>
        obtain ⟨v, y⟩ := x
        exact (collapseLift_pairPoint (σ.equatorLiftClass_infty hn h₁) (v.raise,
          suspendVector k (t, (y : OnePoint (Ambient (equatorCoords n) k))))).trans
            (σ.equatorLiftClass_suspend hn h₁ t v y)

/-- The sphere over the equator, lifted to the model of the equator. -/
def equatorLift : equatorSpectrum (equatorCoords n) ⟶ σ.equatorModel hn where
  hom := σ.equatorLiftHom hn h₁
  comm g := by
    have hz : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    rcases hz g.toAdd with hg | hg
    · obtain rfl : g = 1 := hg
      rw [map_one, map_one]
      exact (Category.id_comp (σ.equatorLiftHom hn h₁)).trans
        (Category.comp_id (σ.equatorLiftHom hn h₁)).symm
    · obtain rfl : g = Multiplicative.ofAdd 1 := hg
      refine Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_)
      rcases j with _ | k
      · intro _
        exact (((σ.equatorDatum hn).centralHom _
          (σ.commute_equatorReflection hn (Multiplicative.ofAdd 1))).map_base 0).symm
      · intro p
        induction (p : OnePoint (EquatorPoint (equatorCoords n) k)) using OnePoint.rec with
        | infty =>
          exact (((σ.equatorDatum hn).centralHom _
            (σ.commute_equatorReflection hn (Multiplicative.ofAdd 1))).map_base (k + 1)).symm
        | coe x =>
          obtain ⟨v, y⟩ := x
          exact (collapseLift_pairPoint (σ.equatorLiftClass_infty hn h₁) (v.negate,
            OnePoint.map (equatorReflect v) (y : OnePoint (Ambient (equatorCoords n) k)))).trans
              (σ.equatorLiftClass_flip hn h₁ v y)

/-- The lift maps to the sphere over the equator. -/
theorem equatorLift_comp_equatorToTarget :
    σ.equatorLift hn h₁ ≫ σ.equatorToTarget hn =
      σ.equatorUnit hn ≫ twistEval _ ≫ σ.sphereClass hn := by
  refine Action.Hom.ext (Spectrum.Hom.ext (funext fun j => ContinuousMap.ext ?_))
  rcases j with _ | k
  · intro _
    exact ((σ.equatorLift hn h₁ ≫ σ.equatorToTarget hn).hom.map_base 0).trans
      ((σ.equatorUnit hn ≫ twistEval _ ≫ σ.sphereClass hn).hom.map_base 0).symm
  · intro p
    induction (p : OnePoint (EquatorPoint (equatorCoords n) k)) using OnePoint.rec with
    | infty =>
      exact ((σ.equatorLift hn h₁ ≫ σ.equatorToTarget hn).hom.map_base (k + 1)).trans
        ((σ.equatorUnit hn ≫ twistEval _ ≫ σ.sphereClass hn).hom.map_base (k + 1)).symm
    | coe x =>
      obtain ⟨v, y⟩ := x
      obtain ⟨g, hg⟩ := (P.equatorFibration hn h₁).exists_rotated
        (UniversalSpace.point, Frame.standard (equatorCoords n) k,
          (y : OnePoint (Ambient (equatorCoords n) k)))
      show (σ.equatorDatumMap hn).pointClass (q := k + 1)
          (σ.equatorLiftClass hn h₁ (v, (y : OnePoint (Ambient (equatorCoords n) k)))) =
        (P.sphereFibration n hn).sphereClass (q := k)
          ((twistEval ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn))).hom.app (k + 1)
            (σ.equatorSpherePath hn (v, (y : OnePoint (Ambient (equatorCoords n) k)))))
      rw [σ.equatorLiftClass_eq hn h₁ hg]
      refine Eq.trans ?_ (congrArg ((P.sphereFibration n hn).sphereClass (q := k))
        (twistEval_apply ((P.sphereFibration n hn).borelSource (σ.sphereSymmetry hn)) (k + 1)
          (σ.equatorSpherePath hn (v, (y : OnePoint (Ambient (equatorCoords n) k)))))).symm
      exact (congrArg (Quotient.mk _) (σ.point_equatorLiftPoint hn h₁ _)).trans
        ((P.sphereFibration n hn).sphereClass_mk (σ.rotated_equatorElement hn h₁ hg)).symm

/-- Contracting the lift gives the collapse of the equator's spheres over the base of the equator,
the last two coordinates exchanged. -/
theorem equatorLift_comp_equatorToTwist (k : ℕ) (x : EquatorPoint (equatorCoords n) k)
    (t : unitInterval) :
    (show Path ((P.plainNormalDatum (equatorCoords n) (equatorNormal n)).basePoint (1 + k + 1))
        ((P.plainNormalDatum (equatorCoords n) (equatorNormal n)).basePoint (1 + k + 1)) from
      (σ.equatorLift hn h₁ ≫ σ.equatorToTwist hn).hom.app (k + 1)
        (x : OnePoint (EquatorPoint (equatorCoords n) k))) t =
      (P.plainNormalDatum (equatorCoords n) (equatorNormal n)).auxClass (lastTurn 0 k)
        (transpose_lastTurn_mul 0 k) ((P.equatorFibration hn h₁).sphereClass
          ((P.equatorFibration hn h₁).baseClass
            (UniversalSpace.map (fun _ => 1) (signJoin x.1))
            (equatorLoopPoint ((x.1, (x.2 : OnePoint _)), t)))) := by
  obtain ⟨v, w⟩ := x
  obtain ⟨g, hg⟩ := (P.equatorFibration hn h₁).exists_rotated
    (UniversalSpace.point, Frame.standard (equatorCoords n) k,
      (w : OnePoint (Ambient (equatorCoords n) k)))
  let C := σ.equatorContraction hn
  let e₀ : UniversalSpace (P.plainNormalDatum (equatorCoords n) (equatorNormal n)).K :=
    UniversalSpace.map (fun _ => 1) (signJoin v)
  have hrot : (P.equatorFibration hn h₁).Rotated
      ((e₀, Frame.standard (equatorCoords n) (1 + k),
        equatorLoopPoint ((v, (w : OnePoint (Ambient (equatorCoords n) k))), t)), g) := by
    intro x hx j
    rcases intervalChart_cases t with rfl | rfl | ⟨a, rfl⟩
    · simp only [equatorLoopPoint_collapse v _ 0 (.inl rfl)] at hx
      exact absurd hx.symm (coe_ne_infty x)
    · simp only [equatorLoopPoint_collapse v _ 1 (.inr (.inl rfl))] at hx
      exact absurd hx.symm (coe_ne_infty x)
    · simp only [equatorLoopPoint, suspendVector_chart, OnePoint.map_some] at hx
      obtain rfl := OnePoint.coe_injective hx
      show frameRadius _ _ * _ = _
      rw [frameRadius_equatorShear v a w, frameCoord_standard, equatorShear_chart_inl]
      exact (hg w rfl j).trans (frameCoord_standard w j)
  show C.pointClass (σ.equatorLiftClass hn h₁ (v, (w : OnePoint _)), t) = _
  rw [σ.equatorLiftClass_eq hn h₁ (q := (v, (w : OnePoint _))) hg]
  refine Eq.trans ?_ (congrArg _ ((P.equatorFibration hn h₁).sphereClass_mk hrot)).symm
  refine congrArg (Quotient.mk _) (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)))
  · show UniversalSpace.map C.hom (_ • UniversalSpace.map _ (signJoin v)) = _ • e₀
    rw [UniversalSpace.map_smul, UniversalSpace.map_map]
    rfl
  · show C.frame (q := k + 1) (_ • (lineFrame _ v).append) = auxFrame (lastTurn 0 k)
      (transpose_lastTurn_mul 0 k) (_ • (Frame.standard (equatorCoords n) (1 + k)).append)
    erw [C.frame_smul (σ.equatorContraction_scales hn _)]
    rw [auxFrame_smul, Frame.append_standard, auxFrame_standard]
    refine congrArg (_ • ·) (Subtype.ext (funext fun i => funext fun a => ?_))
    have hne : coordIncl ((sphereCoords n).erase_subset (n - 1)) i ≠ equatorAxis hn :=
      fun e => (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val e)
    rcases a with a | a
    · simp [C, ThomDatum.Contraction.frame, ThomDatum.Contraction.ambientFun, Frame.append,
        lineFrame, Frame.standard, if_neg hne, Pi.single_apply, eq_comm (a := i)]
    · by_cases ha : (a : ℕ) < k + 1
      · simp only [C, ThomDatum.Contraction.frame, ThomDatum.Contraction.ambientFun,
          Sum.elim_inr, dif_pos ha, Frame.append, Frame.standard]
        generalize (⟨(a : ℕ), ha⟩ : Fin (k + 1)) = b
        induction b using Fin.lastCases <;> simp [lineFrame, hne]
      · simp only [C, ThomDatum.Contraction.frame, ThomDatum.Contraction.ambientFun, Sum.elim_inr,
          dif_neg ha]
        simp [Frame.append, lineFrame, hne, Frame.standard]
  · show C.loopVector (ThomDatum.Contraction.source (σ.equatorLiftPoint hn h₁ _, t)) =
      OnePoint.map (auxVector (lastTurn 0 k)) (collapseVector (Frame.standard _ (1 + k), _))
    let p := σ.equatorLiftPoint hn h₁ ((v, (w : OnePoint (Ambient (equatorCoords n) k))), g)
    let X := σ.equatorReindex hn k (equatorShear v ((splitFirst k).symm (0, w)))
    let τ₀ := radial (frameRadius (Frame.standard (equatorCoords n) k) w)
    have hvec : p.1.2.2 = appendVector k
        (τ₀, (perp (lineFrame (equatorAxis hn) v) X : OnePoint (Ambient (sphereCoords n) k))) := by
      show collapseVector (_, (σ.equatorMiddle hn (v, (w : OnePoint _))).2.2) = _
      rw [σ.coord_equatorMiddle hn, collapseVector_coe, σ.frameRadius_equatorMiddle hn v w 0,
        frameRadius_equatorShear v 0 w]
    rcases intervalChart_cases t with rfl | rfl | ⟨a, rfl⟩
    · rw [C.loopVector_collapse _ (Or.inl rfl), equatorLoopPoint_collapse v _ 0 (.inl rfl)]
      rfl
    · rw [C.loopVector_collapse _ (Or.inr (Or.inl rfl)),
        equatorLoopPoint_collapse v _ 1 (.inr (.inl rfl))]
      rfl
    simp only [equatorLoopPoint, suspendVector_chart, OnePoint.map_some, collapseVector_coe,
      frameRadius_equatorShear v a w, perp_standard]
    rcases intervalChart_cases τ₀ with h | h | ⟨τ, hτ⟩
    · rw [appendVector_collapse (1 + k) _ _ (.inl h)]
      exact C.loopVector_collapse _ (Or.inr (Or.inr
        (hvec.trans (appendVector_collapse k _ _ (.inl h)))))
    · rw [appendVector_collapse (1 + k) _ _ (.inr (.inl h))]
      exact C.loopVector_collapse _ (Or.inr (Or.inr
        (hvec.trans (appendVector_collapse k _ _ (.inr (.inl h))))))
    change C.loopVector (ThomDatum.Contraction.source (p, intervalChart a)) =
      OnePoint.map _ (appendVector (1 + k) (τ₀, _))
    rw [← hτ, appendVector_chart, OnePoint.map_some]
    rw [← hτ, appendVector_chart] at hvec
    let y : ThomDatum.Contraction.Chart (sphereCoords n) (k + 1) :=
      ⟨(a, p.1.2.1, (splitLast k).symm (τ, perp (lineFrame (equatorAxis hn) v) X)), p.2 _ hvec⟩
    have hy : ThomDatum.Contraction.chart y =
        ThomDatum.Contraction.source (p, intervalChart a) :=
      Subtype.ext (Prod.ext rfl (Prod.ext rfl hvec.symm))
    rw [← hy, C.loopVector_chart, OnePoint.coe_eq_coe]
    have hs : p.1.2.1.1 (equatorAxis hn) = (lineFrame (equatorAxis hn) v).append.1
        (equatorAxis hn) := by
      show ((σ.equatorDatum hn).ρ _ • _ : Frame _ _).1 C.special = _
      rw [C.smul_special (σ.equatorContraction_scales hn _)]
      simp [C]
    funext b
    show (splitLast k).symm (τ, perp (lineFrame (equatorAxis hn) v) X) (C.ambientFun (k + 1) b) +
      a * p.1.2.1.1 (equatorAxis hn) (C.ambientFun (k + 1) b) = _
    rw [hs]
    have hperp : ∀ c, perp (lineFrame (equatorAxis hn) v) X c = Sum.elim
        (fun j => if j = equatorAxis hn then (w ∘ Sum.inr) ⬝ᵥ v.1 else 0)
        (fun i => w (Sum.inr i) - ((w ∘ Sum.inr) ⬝ᵥ v.1) * v.1 i) c := by
      intro c
      simp only [perp, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rcases c with j | i
      · rw [Finset.sum_eq_single j (fun l _ hl => by
            by_cases h : l = equatorAxis hn <;> simp [lineFrame, h, hl.symm]) (by simp),
          σ.frameCoord_equatorMiddle hn]
        rcases coord_cases (S := sphereCoords n) (s := n - 1) j with hj | ⟨i, rfl⟩
        · obtain rfl : j = equatorAxis hn := Subtype.ext hj
          simp [X, σ.equatorReindex_shear_axis hn]
        · have hne : coordIncl ((sphereCoords n).erase_subset (n - 1)) i ≠ equatorAxis hn :=
            fun e => (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val e)
          simp [X, σ.equatorReindex_shear_inl hn, lineFrame, hne]
      · rw [Finset.sum_eq_zero fun l _ => ?_]
        · simp [X, σ.equatorReindex_shear_inr hn]
          ring
        · rw [σ.frameCoord_equatorMiddle hn]
          by_cases h : l = equatorAxis hn <;> simp [lineFrame, h]
    rw [funext hperp]
    rcases b with i | b
    · have hne : coordIncl ((sphereCoords n).erase_subset (n - 1)) i ≠ equatorAxis hn :=
        fun e => (Finset.mem_erase.1 i.2).1 (congrArg Subtype.val e)
      simp [C, ThomDatum.Contraction.ambientFun, splitLast, hne, Frame.append, lineFrame,
        auxVector]
    · rw [auxVector, Sum.elim_inr, lastTurn_zero_mulVec]
      rcases lt_trichotomy (b : ℕ) k with hb | hb | hb
      · have h1 : (b : ℕ) < k + 1 := by omega
        rw [if_neg (by omega), if_neg (by omega)]
        obtain ⟨b, rfl⟩ : ∃ b' : Fin (1 + k), b'.castSucc = b := ⟨⟨b, by omega⟩, rfl⟩
        simp only [Fin.val_castSucc] at hb h1
        simp only [C, ThomDatum.Contraction.ambientFun, Sum.elim_inr, Fin.val_castSucc, dif_pos h1,
          Function.comp_apply]
        rw [show (⟨(b : ℕ), h1⟩ : Fin (k + 1)) = (⟨b, hb⟩ : Fin k).castSucc from rfl]
        simp [splitLast, Frame.append, lineFrame, equatorShear_chart_inr, hb, -Fin.castSucc_mk]
        ring
      · rw [if_pos hb]
        have h1 : (b : ℕ) < k + 1 := by omega
        simp only [C, ThomDatum.Contraction.ambientFun, Sum.elim_inr, dif_pos h1]
        rw [show (⟨(b : ℕ), h1⟩ : Fin (k + 1)) = Fin.last k from Fin.ext hb,
          Function.comp_apply, show (⟨k + 1, by omega⟩ : Fin (1 + k + 1)) = Fin.last (1 + k) from
            Fin.ext (by simp; omega)]
        simp [splitLast, Frame.append, lineFrame]
      · have h1 : ¬(b : ℕ) < k + 1 := by omega
        rw [if_neg (by omega), if_pos (by omega)]
        simp only [C, ThomDatum.Contraction.ambientFun, Sum.elim_inr, dif_neg h1]
        rw [Function.comp_apply, show (⟨k, by omega⟩ : Fin (1 + k + 1)) =
          (⟨k, by omega⟩ : Fin (1 + k)).castSucc from rfl]
        simp [splitLast, Frame.append, lineFrame, equatorShear_chart_inr, -Fin.castSucc_mk]

end Splitting

end StableSymmetryType

end StableHomotopy

end Canon

end
