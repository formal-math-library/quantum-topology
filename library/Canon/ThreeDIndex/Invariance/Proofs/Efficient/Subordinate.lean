/-
Triangulations subordinate to the Epstein–Penner decomposition are 1-efficient.
-/
import Canon.Bridge.Proofs.TuraevViro.TorusBoundary
import Canon.Lemmas.SpineCalculus.EpsteinPenner.CanonicalCells
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Developed
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Lift
import Canon.ThreeDIndex.Invariance.Proofs.Subordination

/-!
# Subordinate triangulations are 1-efficient

The angles of the ideal tetrahedra with the vertices of the lifts are non-negative, sum to `π` in
every tetrahedron and to `2π` around every edge, and are `0`, `0`, `π` exactly on the tetrahedra
of the bridges.  Every tetrahedron is forced by them: the solid ones by their three positive
angles and a layered one by those laid down before it.

## Main results

* `SpineCalculus.cellsSeparated_isCanonicalCell`: canonical cells are separated by linear forms.
* `SpineCalculus.isOneEfficient_of_isSubordinate`: subordinate triangulations are 1-efficient.
* `SpineCalculus.properties_of_isSubordinate`: with torus boundary they have torus cusps, are
  1-efficient and have as many edges as tetrahedra.
-/

noncomputable section

open Complex Function Hyperbolic TuraevViro TuraevViro.GluedTetrahedra
open scoped Manifold OnePoint

namespace SpineCalculus

/-- The trace of the null matrix of a point at infinity is positive. -/
theorem trace_idealPointMatrix_pos (p : OnePoint ℂ) :
    0 < (idealPointMatrix p 0 0).re + (idealPointMatrix p 1 1).re := by
  induction p using OnePoint.rec with
  | infty => simp [idealPointMatrix]
  | coe x =>
    simp only [idealPointMatrix, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ofReal_re, one_re]
    linarith [normSq_nonneg x]

/-- The canonical cells are separated by linear forms on Hermitian matrices. -/
theorem cellsSeparated_isCanonicalCell {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
    (hS : S.IsOriented) {k : ℕ} (g : Fin k → Matrix.SpecialLinearGroup (Fin 2) ℂ) :
    CellsSeparated {P | S.IsCanonicalCell g P} := by
  intro P hP Q hQ hne
  obtain ⟨f, hpos, -, hzero, r, hr, hr'⟩ :=
    EpsteinPenner.exists_separating_canonicalCell hS hP hQ hne
  let c : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun A => ![2 * (A 0 1).re, 2 * (A 0 1).im, (A 0 0).re - (A 1 1).re]
      map_add' := fun A B => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun a A => by ext i; fin_cases i <;> simp <;> ring }
  let t : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun A => (A 0 0).re + (A 1 1).re
      map_add' := fun A B => by simp; ring
      map_smul' := fun a A => by simp; ring }
  have htp : ∀ p, 0 < t (idealPointMatrix p) := trace_idealPointMatrix_pos
  set L : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℝ] ℝ := f.linear ∘ₗ c + f 0 • t
  have hL : ∀ p, L (idealPointMatrix p) = t (idealPointMatrix p) * f (kleinPoint p) := by
    intro p
    have hd : f (kleinPoint p) = f.linear (kleinPoint p) + f 0 := by
      have := congrFun f.decomp (kleinPoint p)
      simpa using this
    have hk : c (idealPointMatrix p) = t (idealPointMatrix p) • kleinPoint p := by
      show _ = _ • (t (idealPointMatrix p))⁻¹ • _
      rw [smul_smul, mul_inv_cancel₀ (htp p).ne', one_smul]
      rfl
    rw [hd, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, hk, map_smul,
      smul_eq_mul, smul_eq_mul]
    ring
  refine ⟨L, fun p hp => ?_, fun p hp => ?_, r, hr, fun hrQ => hr'.ne' ?_⟩
  · rw [hL]
    exact mul_nonneg (htp p).le (hpos p hp)
  · rw [hL, mul_eq_zero, or_iff_right (htp p).ne']
    exact ⟨fun h0 => ((Set.ext_iff.1 hzero p).1 ⟨hp, h0⟩).2,
      fun h0 => ((Set.ext_iff.1 hzero p).2 ⟨hp, h0⟩).2⟩
  · exact ((Set.ext_iff.1 hzero r).2 ⟨hr, hrQ⟩).2

/-- Four different points common to two cells have a real label. -/
theorem im_edgeShape_eq_zero_of_subset_inter {C : Set (Set (OnePoint ℂ))} (hC : CellsSeparated C)
    {P Q : Set (OnePoint ℂ)} (hP : P ∈ C) (hQ : Q ∈ C) (hne : P ≠ Q) {p : Fin 4 → OnePoint ℂ}
    (hp : Injective p) (hsub : Set.range p ⊆ P ∩ Q) : (edgeShape p).im = 0 := by
  obtain ⟨L, -, hzero, r, hr, hr'⟩ := hC P hP Q hQ hne
  have hz : ∀ j, L (idealPointMatrix (p j)) = 0 := fun j =>
    (hzero _ (hsub ⟨j, rfl⟩).1).2 (hsub ⟨j, rfl⟩).2
  have hnot : ∀ j, p j ≠ r := fun j e => hr' (e ▸ (hsub ⟨j, rfl⟩).2)
  have hrL : L (idealPointMatrix r) ≠ 0 := fun e => hr' ((hzero r hr).1 e)
  obtain ⟨β, hβ⟩ := exists_re_mul_eq_form L (x₀ := p 2)
    (hp.ne (show (0 : Fin 4) ≠ 1 by decide)) (hp.ne (by decide)) (hp.ne (by decide)) (hz 0) (hz 1)
  have hone : edgeShape ![p 0, p 1, p 2, p 2] = 1 := by
    have h02 : idealBracket (p 0) (p 2) ≠ 0 := fun e =>
      hp.ne (show (0 : Fin 4) ≠ 2 by decide) (idealBracket_eq_zero_iff.1 e)
    have h12 : idealBracket (p 1) (p 2) ≠ 0 := fun e =>
      hp.ne (show (1 : Fin 4) ≠ 2 by decide) (idealBracket_eq_zero_iff.1 e)
    simp only [edgeShape_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    field_simp
  obtain ⟨s, hs, e⟩ := hβ (p 2) (hp.ne (by decide)) (hp.ne (by decide))
  rw [hz 2, hone, mul_one] at e
  have hre : β.re = 0 := (mul_eq_zero.1 e.symm).resolve_left hs.ne'
  obtain ⟨sr, -, er⟩ := hβ r (hnot 0) (hnot 1)
  have him : β.im ≠ 0 := fun h0 => hrL (by rw [er, mul_re, hre, h0]; ring)
  obtain ⟨s3, hs3, e3⟩ := hβ (p 3) (hp.ne (by decide)) (hp.ne (by decide))
  rw [show ![p 0, p 1, p 2, p 3] = p by funext j; fin_cases j <;> rfl, hz 3, mul_re, hre,
    zero_mul, zero_sub] at e3
  simpa [hs3.ne', him] using e3.symm

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  {T : GluedTetrahedra M} {S : CompleteStructure ↥((𝓡∂ 3).interior M)}
  {v : T.Lift S → Fin 4 → OnePoint ℂ}

/-- A filled set of lifts has distinct vertices with labels in the closed upper half plane. -/
theorem injective_and_im_nonneg_of_isFilled {C : Set (Set (OnePoint ℂ))} (hC : CellsSeparated C)
    (hfill : IsFilled v C) (L : T.Lift S) :
    Injective (v L) ∧ ∀ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 →
      0 ≤ (edgeShape (v L ∘ π)).im := by
  rcases hfill.2.2 L with ⟨P, -, -, hpos⟩ | ⟨P, hP, Q, hQ, hne, -, l, hl, hL⟩
  · obtain ⟨hinj, him⟩ := isPositiveTetrahedron_iff_im_pos.1 hpos
    exact ⟨hinj, fun π hπ => ((im_edgeShape_comp_pos_iff hinj π hπ).2 him).le⟩
  · obtain ⟨hinj, hsub⟩ := injective_and_range_subset_of_isLayered hl L hL
    exact ⟨hinj, fun π _ => (im_edgeShape_eq_zero_of_subset_inter hC hP hQ hne
      (hinj.comp π.injective) ((Set.range_comp_subset_range _ _).trans hsub)).ge⟩

variable [T2Space M] [CompactSpace M] {h : T.IsOrientedIdeal} {hS : S.IsOriented}
  {hv : ∀ L : T.Lift S, L.HasIdealVertices (v L)} {hinj : ∀ L, Injective (v L)}
  {him : ∀ L (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 → 0 ≤ (edgeShape (v L ∘ π)).im}
  {C : Set (Set (OnePoint ℂ))}

/-- Solid lifts have positive angles. -/
theorem arg_edgeShape_points_pos (x : LiftSystem.LiftedWedge (liftSystem T S h hS v hv hinj him))
    (hpos : IsPositiveTetrahedron ((liftSystem T S h hS v hv hinj him).vert x.1)) :
    0 < arg (edgeShape ((liftSystem T S h hS v hv hinj him).points x)) := by
  obtain ⟨hi, hp⟩ := isPositiveTetrahedron_iff_im_pos.1 hpos
  have hp' := (im_edgeShape_comp_pos_iff hi _ x.2.2).2 hp
  refine lt_of_le_of_ne (arg_nonneg_iff.2 hp'.le) fun e => hp'.ne' ?_
  exact (arg_eq_zero_iff.1 e.symm).2

/-- The solid lifts in a cell are a stage over each of its 2-cells. -/
theorem isStage_sidesAlong (hC : CellsSeparated C) {P P' : Set (OnePoint ℂ)} (hP : P ∈ C)
    (hP' : P' ∈ C) (hne : P ≠ P') {o : OnePoint ℂ} (ho : o ∈ P) (ho' : o ∉ P') :
    (liftSystem T S h hS v hv hinj him).IsStage P P' o (sidesAlong v P P')
      {L : T.Lift S | IsSolidIn v P L} where
  solid L h1 h2 := ⟨h1, h2⟩
  sub L hL := hL.1
  below s hs := hs.1
  closed L hL b hb := Or.inr ⟨hL, fun a ha => (hb a ha).2⟩
  back x hx := ⟨x, 0, rfl, fun i hi => by obtain rfl := Nat.le_zero.1 hi; exact hx.1,
    arg_edgeShape_points_pos x hx.1.2⟩
  side := by
    rintro ⟨L, b⟩ ⟨⟨hLP, hLpos⟩, hb⟩
    refine ⟨fun a ha => ⟨hLP ⟨a, rfl⟩, hb a ha⟩, ?_⟩
    obtain ⟨hi, hp⟩ := isPositiveTetrahedron_iff_im_pos.1 hLpos
    obtain ⟨π, hπ, -, h3⟩ := exists_even_ordering_last (b + 1) b
      ((by decide : ∀ b : Fin 4, b + 1 ≠ b) b)
    set x : LiftSystem.LiftedWedge (liftSystem T S h hS v hv hinj him) := (L, ⟨π, hπ⟩)
    have hx : ∀ j, j ≠ 3 → (liftSystem T S h hS v hv hinj him).points x j ∈ P ∩ P' := fun j hj =>
      ⟨hLP ⟨π j, rfl⟩, hb _ (h3 ▸ π.injective.ne hj)⟩
    have hp' : 0 < ((liftSystem T S h hS v hv hinj him).coordOf x
        ((liftSystem T S h hS v hv hinj him).points x 3)).im := by
      rw [LiftSystem.coordOf, ← (liftSystem T S h hS v hv hinj him).update_three_eq_coordOf,
        update_eq_self]
      exact (im_edgeShape_comp_pos_iff hi π hπ).2 hp
    obtain ⟨hiff, -⟩ := LiftSystem.im_coordOf_of_mem hC hP hP' hne ho ho' x hx ho
      (fun e => ho' (e ▸ (hx 0 (by decide)).2)) (fun e => ho' (e ▸ (hx 1 (by decide)).2))
    obtain ⟨-, hsign⟩ := LiftSystem.im_coordOf_of_mem hC hP hP' hne ho ho' x hx
      (p := (liftSystem T S h hS v hv hinj him).points x 3) (hLP ⟨π 3, rfl⟩)
      (((liftSystem T S h hS v hv hinj him).points_injective x).ne (by decide))
      (((liftSystem T S h hS v hv hinj him).points_injective x).ne (by decide))
    have ho'' : 0 < ((liftSystem T S h hS v hv hinj him).coordOf x o).im :=
      lt_of_le_of_ne (nonneg_of_mul_nonneg_right hsign hp') fun e => ho' (hiff.1 e.symm)
    have hio : Injective (update (v L) b o) := by
      intro u u' e
      by_cases hu : u = b <;> by_cases hu' : u' = b
      · exact hu.trans hu'.symm
      · simp only [hu, update_self, update_of_ne hu'] at e
        exact absurd (e ▸ hb u' hu') ho'
      · simp only [hu', update_self, update_of_ne hu] at e
        exact absurd (e.symm ▸ hb u hu) ho'
      · simp only [update_of_ne hu, update_of_ne hu'] at e
        exact hi e
    rw [LiftSystem.coordOf, ← (liftSystem T S h hS v hv hinj him).update_three_eq_coordOf,
      LiftSystem.points, ← update_comp_eq_of_injective _ π.injective, h3] at ho''
    exact (im_edgeShape_comp_pos_iff hio π hπ).1 ho''

/-- A property of lifts that passes from those below to each lift laid on them holds for the
whole layering. -/
theorem forall_mem_of_isLayered (hC : CellsSeparated C) {P P' : Set (OnePoint ℂ)} (hP : P ∈ C)
    (hP' : P' ∈ C) (hne : P ≠ P') {o : OnePoint ℂ} (ho : o ∈ P) (ho' : o ∉ P')
    (R : T.Lift S → Prop)
    (hstep : ∀ (X : Set ((liftSystem T S h hS v hv hinj him).Lifted × Fin 4))
        (B : Set (liftSystem T S h hS v hv hinj him).Lifted) L a a' s s',
      (liftSystem T S h hS v hv hinj him).IsStage P P' o X B →
        LiftSystem.IsLaidOn (D := liftSystem T S h hS v hv hinj him) P P' X L a a' s s' →
        (∀ M' ∈ B, R M') → R L)
    {X Y : Set (T.Lift S × Fin 4)} {l : List (T.Lift S)}
    (hl : IsLayered v (P ∩ P') X l Y) {B : Set (T.Lift S)}
    (hst : (liftSystem T S h hS v hv hinj him).IsStage P P' o X B)
    (hB : ∀ M' ∈ B, R M') : ∀ L ∈ l, R L := by
  induction hl generalizing B with
  | nil => simp
  | @cons X Y L l s s' a a' hX hs hs' hne' hg hg' _ ih =>
    have hlaid : LiftSystem.IsLaidOn (D := liftSystem T S h hS v hv hinj him) P P' X L a a' s s' :=
      ⟨hs, hs', hne', (eq_neighbourLift hg.1).symm, hg.2.1, (eq_neighbourLift hg'.1).symm,
        hg'.2.1, (injective_and_range_subset_of_isGluedSide hX hs hs' hne' hg hg').2⟩
    have hR : R L := hstep X B L a a' s s' hst hlaid hB
    intro M' hM'
    rcases List.mem_cons.1 hM' with rfl | hM'
    · exact hR
    · refine ih (hst.step hlaid hC hP hP' hne ho ho') (fun N hN => ?_) M' hM'
      rcases hN with rfl | hN
      · exact hR
      · exact hB N hN

/-- A property of lifts that holds for the solid ones and passes to lifts laid on others holds
for every lift. -/
theorem forall_of_isFilled (hC : CellsSeparated C) (hfill : IsFilled v C) (R : T.Lift S → Prop)
    (hsolid : ∀ L, IsPositiveTetrahedron (v L) → R L)
    (hstep : ∀ P ∈ C, ∀ P' ∈ C, P ≠ P' → ∀ o ∈ P, o ∉ P' →
      ∀ (X : Set ((liftSystem T S h hS v hv hinj him).Lifted × Fin 4)) 
          (B : Set (liftSystem T S h hS v hv hinj him).Lifted) L a a' s s',
        (liftSystem T S h hS v hv hinj him).IsStage P P' o X B →
          LiftSystem.IsLaidOn (D := liftSystem T S h hS v hv hinj him) P P' X L a a' s s' →
          (∀ M' ∈ B, R M') → R L) (L : T.Lift S) : R L := by
  rcases hfill.2.2 L with ⟨P, -, -, hpos⟩ | ⟨P, hP, P', hP', hne, -, l, hl, hL⟩
  · exact hsolid L hpos
  · obtain ⟨_, -, -, o, ho, ho'⟩ := hC P hP P' hP' hne
    exact forall_mem_of_isLayered hC hP hP' hne ho ho' R (hstep P hP P' hP' hne o ho ho') hl
      (isStage_sidesAlong hC hP hP' hne ho ho') (fun M' hM' => hsolid M' hM'.2) L hL

/-- With torus cusps the angles around every edge sum to `2π`. -/
theorem sum_arg_shape_edge (hT : T.IsTorusCusped) (hC : CellsSeparated C)
    (hfill : IsFilled v C) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * arg ((liftSystem T S h hS v hv hinj him).shape t j) =
      2 * Real.pi := by
  refine (liftSystem T S h hS v hv hinj him).sum_arg_shape_of_posEdge hT (fun w => ?_) e
  have hedge : ∀ L : T.Lift S, ∀ x : LiftSystem.LiftedWedge (liftSystem T S h hS v hv hinj him),
      x.1 = L →
      (liftSystem T S h hS v hv hinj him).PosEdge (edgeAtWedge
          ((liftSystem T S h hS v hv hinj him).wedge x)) :=
    forall_of_isFilled (h := h) (hS := hS) (hv := hv) (hinj := hinj) (him := him) hC hfill _
      (fun L hpos x hx => ⟨(liftSystem T S h hS v hv hinj him).wedge x, rfl, by
        show 0 < arg ((liftSystem T S h hS v hv hinj him).shape
            ((liftSystem T S h hS v hv hinj him).tet x.1) _)
        rw [← (liftSystem T S h hS v hv hinj him).edgeShape_points]
        exact arg_edgeShape_points_pos x (hx.symm ▸ hpos)⟩)
      fun P hP P' hP' hne o ho ho' X B L a a' s s' hst hl _ x hx =>
        hst.posEdge_of_step hl hC hP hP' hne ho ho' x hx
  obtain ⟨t, π⟩ := w
  obtain ⟨L, rfl⟩ := (liftSystem T S h hS v hv hinj him).exists_lift t
  exact hedge L (L, π) rfl

include h hS hv hinj him in
/-- With torus cusps the angles force every tetrahedron, so the triangulation is 1-efficient. -/
theorem isOneEfficient_of_isFilled (hT : T.IsTorusCusped) (hC : CellsSeparated C)
    (hfill : IsFilled v C) : T.IsOneEfficient := by
  have hedge := sum_arg_shape_edge (h := h) (hS := hS) (hv := hv) (hinj := hinj) (him := him)
    hT hC hfill
  have hsum : ∀ z : LiftSystem.LiftedWedge (liftSystem T S h hS v hv hinj him),
      (liftSystem T S h hS v hv hinj him).angle z (wedgePeriod h
          ((liftSystem T S h hS v hv hinj him).wedge z)) = 2 * Real.pi := fun z =>
    ((liftSystem T S h hS v hv hinj him).angle_period z).trans (hedge _)
  have hplaced : (liftSystem T S h hS v hv hinj him).IsPlaced C := fun L =>
    (hfill.2.2 L).imp (fun ⟨P, hP, hL⟩ => ⟨P, hP, hL⟩)
      fun ⟨P, hP, P', hP', hne, _, l, hl, hL⟩ =>
        ⟨P, hP, P', hP', hne, (injective_and_range_subset_of_isLayered hl L hL).2⟩
  have hsign : ∀ j, Equiv.Perm.sign (typePerm j) = 1 := by decide +kernel
  have htype : ∀ j, (leadingEdge (typePerm j)).parameterIndex = j := by decide +kernel
  have hF : ∀ L : T.Lift S, Forced h (liftSystem T S h hS v hv hinj him).unitAngle L.tet :=
    forall_of_isFilled (h := h) (hS := hS) (hv := hv) (hinj := hinj) (him := him) hC hfill _
      (fun L hpos => Forced.pos fun j => by
        have hp := arg_edgeShape_points_pos (h := h) (hS := hS) (hv := hv) (hinj := hinj)
          (him := him) (L, ⟨typePerm j, hsign j⟩) hpos
        rw [(liftSystem T S h hS v hv hinj him).edgeShape_points, show wedgeType
            ((liftSystem T S h hS v hv hinj him).wedge (L, ⟨typePerm j, hsign j⟩)) = j
          from htype j] at hp
        exact div_pos hp Real.pi_pos)
      fun P hP P' hP' hne o ho ho' X B L a a' s s' hst hl hB =>
        hst.forced_of_step hl hC hP hP' hne ho ho' hplaced hsum hB
  refine (liftSystem T S h hS v hv hinj him).isOneEfficient_of_forced hT fun t => ?_
  obtain ⟨L, rfl⟩ := (liftSystem T S h hS v hv hinj him).exists_lift t
  exact hF L

/-- **A triangulation subordinate to the Epstein–Penner decomposition is 1-efficient.** -/
theorem isOneEfficient_of_isSubordinate (hS : S.IsOriented) (hT : T.IsTorusCusped)
    (hsub : T.IsSubordinate S) : T.IsOneEfficient := by
  obtain ⟨k, g, v, -, hv, hfill⟩ := exists_isFilled_of_isSubordinate hsub
  have hC := cellsSeparated_isCanonicalCell hS g
  exact isOneEfficient_of_isFilled (h := hT.1) (hS := hS) (hv := hv)
    (hinj := fun L => (injective_and_im_nonneg_of_isFilled hC hfill L).1)
    (him := fun L => (injective_and_im_nonneg_of_isFilled hC hfill L).2) hT hC hfill

/-- A subordinate triangulation of a manifold bounded by tori has torus cusps, is 1-efficient
and has as many edges as tetrahedra. -/
theorem properties_of_isSubordinate {r : ℕ} (hS : S.IsOriented)
    (hM : Nonempty (Manifold3.BoundaryTori M r)) (hsub : T.IsSubordinate S) :
    T.IsTorusCusped ∧ T.IsOneEfficient ∧ Fintype.card T.Edge = Fintype.card T.Tet := by
  have hT := hsub.1.isTorusCusped hM
  exact ⟨hT, isOneEfficient_of_isSubordinate hS hT hsub, hT.card_edge_eq_card_tet⟩

end SpineCalculus

end
