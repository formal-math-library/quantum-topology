/-
Developed triangulations whose angles force every tetrahedron are 1-efficient.
-/
import Canon.ThreeDIndex.Invariance.Proofs.Development
import Canon.ThreeDIndex.Invariance.Proofs.Efficient.Layering
import Canon.ThreeDIndex.Invariance.Proofs.Lift.Basic

/-!
# Developed triangulations

In a development whose group fixes no two different points but by the identity, the translates of
the tetrahedra close up around every edge, so with distinct vertices and labels in the closed upper
half plane they form a lift system.  If its angles force every tetrahedron, every edge carries a
positive angle, the angles around it sum to `2π`, and the triangulation is 1-efficient.

## Main results

* `SpineCalculus.Development.liftSystem`: the lift system of a development.
* `SpineCalculus.LiftSystem.sum_arg_shape_of_posEdge`: the angles around an edge sum to `2π`.
* `SpineCalculus.LiftSystem.isOneEfficient_of_forced`: forced tetrahedra give 1-efficiency.
-/

noncomputable section

open Complex Function Hyperbolic Hyperbolic.CompleteStructure TuraevViro TuraevViro.GluedTetrahedra
open scoped OnePoint MatrixGroups

namespace SpineCalculus

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace LiftSystem

variable {h : T.IsOrientedIdeal} (D : LiftSystem T h)

/-- With torus cusps, if every edge carries a positive angle, the angles around it sum to `2π`. -/
theorem sum_arg_shape_of_posEdge (hT : T.IsTorusCusped)
    (hpos : ∀ w : T.Wedge, D.PosEdge (edgeAtWedge w)) (e : T.Edge) :
    ∑ t, ∑ j, (T.edgeCount e t j : ℝ) * arg (D.shape t j) = 2 * Real.pi := by
  classical
  refine sum_arg_eq_two_pi hT _ (fun t j => (D.shape_im_nonneg t j).1)
    (fun t j => (D.shape_im_nonneg t j).2) D.sum_arg_shape D.prod_shape (fun w => ?_) e
  obtain ⟨w₀, hw₀, hp⟩ := hpos w
  have hrow : 0 < ∑ w' ∈ wedgeCycle hT.1 w, arg (D.shape w'.1 (wedgeType w')) := by
    rw [sum_cycle_eq hT.1 (fun t j => arg (D.shape t j)), ← hw₀,
      ← sum_cycle_eq hT.1 (fun t j => arg (D.shape t j))]
    exact Finset.sum_pos' (fun _ _ => arg_nonneg_iff.2 (D.shape_im_nonneg _ _).1)
      ⟨w₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, Equiv.Perm.SameCycle.refl _ _⟩, hp⟩
  by_contra hall
  push Not at hall
  exact hrow.not_ge (Finset.sum_nonpos fun w' hw' => hall w' (Finset.mem_filter.1 hw').2)

/-- A wedge of positive angle is not the only one around its edge. -/
theorem nextWedge_ne_self {w : T.Wedge} (hw : 0 < arg (D.shape w.1 (wedgeType w))) :
    nextWedgePerm h w ≠ w := by
  intro he
  have h1 : wedgePeriod h w = 1 := minimalPeriod_eq_one_iff_isFixedPt.2 he
  have := D.prod_shape w
  rw [h1, Finset.prod_range_one, pow_zero, Equiv.Perm.one_apply] at this
  rw [this, arg_one] at hw
  exact lt_irrefl _ hw

/-- Every edge of a forced tetrahedron carries a positive angle. -/
theorem posEdge_of_forced {t : T.Tet} (hF : Forced h D.unitAngle t) :
    ∀ w : T.Wedge, w.1 = t → D.PosEdge (edgeAtWedge w) := by
  induction hF with
  | pos hall =>
    rintro w rfl
    exact ⟨w, rfl, (div_pos_iff_of_pos_right Real.pi_pos).1 (hall _)⟩
  | step v hv _ ih =>
    intro w hw
    have hvpos : 0 < arg (D.shape v.1 (wedgeType v)) := (div_pos_iff_of_pos_right Real.pi_pos).1 hv
    have key : ∀ π ρ : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 → Equiv.Perm.sign ρ = 1 →
        (leadingEdge π).parameterIndex = (leadingEdge ρ).parameterIndex ∨
          ∃ τ : Equiv.Perm (Fin 4), Equiv.Perm.sign τ = 1 ∧ leadingEdge τ = leadingEdge π ∧
            (τ 2 = ρ 2 ∨ τ 2 = ρ 3) := by
      decide +kernel
    rcases key w.2.1 v.2.1 w.2.2 v.2.2 with htype | ⟨τ, hτ, hlead, hside⟩
    · exact ⟨w, rfl, by rw [hw, wedgeType, htype]; exact hvpos⟩
    · set u : T.Wedge := (v.1, ⟨τ, hτ⟩) with hu
      have he : edgeAtWedge w = edgeAtWedge (nextWedge h u) := by
        rw [edgeAtWedge_nextWedge, edgeAtWedge, edgeAtWedge, hw, hu, hlead]
      rw [he]
      rcases hside with e | e
      · refine ih (nextWedgePerm h v) ⟨1, by rw [zpow_one]⟩ (D.nextWedge_ne_self hvpos) _ ?_
        show (T.neighbourSide v.1 (τ 2)).1 = (T.neighbourSide v.1 (v.2.1 2)).1
        rw [e]
      · have hne : (nextWedgePerm h).symm v ≠ v := fun e' =>
          D.nextWedge_ne_self hvpos (by conv_lhs => rw [← e', Equiv.apply_symm_apply])
        refine ih _ ⟨-1, by rw [zpow_neg_one]; rfl⟩ hne _ ?_
        show (T.neighbourSide v.1 (τ 2)).1 = _
        set y := (nextWedgePerm h).symm v with hy
        have h3 : (v.1, v.2.1 3) = T.neighbourSide y.1 (y.2.1 2) := by
          have := nextWedge_three h y
          rwa [show nextWedge h y = v from (nextWedgePerm h).apply_symm_apply v] at this
        rw [e, show v.1 = (T.neighbourSide y.1 (y.2.1 2)).1 from congrArg Prod.fst h3,
          show v.2.1 3 = (T.neighbourSide y.1 (y.2.1 2)).2 from congrArg Prod.snd h3,
          T.neighbourSide_neighbourSide]

/-- With torus cusps, a lift system whose angles force every tetrahedron shows that the
triangulation is 1-efficient. -/
theorem isOneEfficient_of_forced (hT : T.IsTorusCusped)
    (hF : ∀ t, Forced h D.unitAngle t) : T.IsOneEfficient := by
  have hedge := D.sum_arg_shape_of_posEdge hT fun w => D.posEdge_of_forced (hF w.1) w rfl
  refine SpineCalculus.isOneEfficient_of_forced hT
    (fun t j => div_nonneg (arg_nonneg_iff.2 (D.shape_im_nonneg t j).1) Real.pi_pos.le)
    (fun t => ?_) (fun e => ?_) hF
  · simp only [← Finset.sum_div, D.sum_arg_shape]
    exact div_self Real.pi_pos.ne'
  · simp only [mul_div_assoc', ← Finset.sum_div, hedge e]
    field_simp

end LiftSystem

namespace Development

variable {G P : Type*} [Group G] [MulAction G P] (D : Development T G P) {emb : P → OnePoint ℂ}

/-- Turning a translate of a tetrahedron around an edge. -/
def turn (h : T.IsOrientedIdeal) (x : (G × T.Tet) × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π =
    1}) :
    (G × T.Tet) × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1} :=
  ((x.1.1 * D.deck x.1.2 (x.2.1 2), (T.neighbourSide x.1.2 (x.2.1 2)).1),
    (nextWedge h (x.1.2, x.2)).2)

/-- Repeated turning lies over the next wedges and keeps the ends of the edge. -/
theorem turn_iterate (h : T.IsOrientedIdeal)
    (x : (G × T.Tet) × {π : Equiv.Perm (Fin 4) // Equiv.Perm.sign π = 1}) (n : ℕ) :
    (((D.turn h)^[n] x).1.2, ((D.turn h)^[n] x).2) = (nextWedgePerm h ^ n) (x.1.2, x.2) ∧
      ∀ i : Fin 4, i = 0 ∨ i = 1 →
        ((D.turn h)^[n] x).1.1 • D.vertex ((D.turn h)^[n] x).1.2 (((D.turn h)^[n] x).2.1 i) =
          x.1.1 • D.vertex x.1.2 (x.2.1 i) := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    simp only [iterate_succ_apply', pow_succ', Equiv.Perm.mul_apply]
    refine ⟨by rw [← ih.1]; rfl, fun i hi => ?_⟩
    rw [← ih.2 i hi]
    generalize (D.turn h)^[n] x = y
    show (y.1.1 * D.deck _ _) • _ = _
    rw [mul_smul]
    congr 1
    have hi' : Equiv.swap (2 : Fin 4) 3 i = i := by rcases hi with rfl | rfl <;> decide
    simp only [turn, nextWedge, Equiv.Perm.mul_apply, hi']
    refine D.vertex_neighbour _ _ _ (y.2.1.injective.ne ?_)
    rcases hi with rfl | rfl <;> decide

/-- The translates of the tetrahedra of a development as a lift system. -/
def liftSystem (h : T.IsOrientedIdeal)
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1) (hemb : Injective emb)
    (hmoeb : ∀ g : G, ∃ A : SL(2, ℂ), ∀ p, emb (g • p) = moebiusAtInfinity A (emb p))
    (hinj : ∀ t, Injective (D.vertex t))
    (him : ∀ t (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
      0 ≤ (edgeShape (emb ∘ D.vertex t ∘ π)).im) : LiftSystem T h where
  Lifted := G × T.Tet
  tet := Prod.snd
  vert L a := emb (L.1 • D.vertex L.2 a)
  nb L b := (L.1 * D.deck L.2 b, (T.neighbourSide L.2 b).1)
  exists_lift t := ⟨(1, t), rfl⟩
  tet_nb _ _ := rfl
  nb_nb L b := Prod.ext (by rw [D.deck_neighbour, mul_inv_cancel_right])
    (by rw [T.neighbourSide_neighbourSide])
  vert_nb L b a ha := by rw [mul_smul, D.vertex_neighbour L.2 b a ha]
  edgeShape_eq := by
    rintro ⟨g, t⟩ ⟨g', t'⟩ (rfl : t = t') π
    obtain ⟨A, hA⟩ := hmoeb (g' * g⁻¹)
    have e : (fun a => emb (g' • D.vertex t a)) =
        fun a => Matrix.SpecialLinearGroup.toGL A • emb (g • D.vertex t a) := funext fun a =>
      (congrArg emb (by rw [smul_smul, inv_mul_cancel_right])).trans (hA (g • D.vertex t a))
    simp only [edgeShape, e]
    exact (shapeParameter_smul A _).symm.trans (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  injective_vert L := hemb.comp ((MulAction.injective L.1).comp (hinj L.2))
  im_nonneg L π hπ := by
    obtain ⟨A, hA⟩ := hmoeb L.1
    refine le_of_le_of_eq (him L.2 π hπ) (congrArg Complex.im ?_)
    simp only [edgeShape, show (fun a => emb (L.1 • D.vertex L.2 a)) =
      fun a => Matrix.SpecialLinearGroup.toGL A • emb (D.vertex L.2 a) from funext fun a => hA _]
    exact (shapeParameter_smul A _).symm.trans (congrArg _ (funext fun i => by fin_cases i <;> rfl))
  closing L π := by
    obtain ⟨hw, hfix⟩ := D.turn_iterate h (L, π) (wedgePeriod h (L.2, π))
    rw [pow_wedgePeriod] at hw
    show ((D.turn h)^[wedgePeriod h (L.2, π)] (L, π)).1 = L
    generalize (D.turn h)^[wedgePeriod h (L.2, π)] (L, π) = y at hw hfix
    obtain ⟨⟨g, t⟩, ρ⟩ := y
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hw
    obtain rfl : t = L.2 := h1
    obtain rfl : ρ = π := h2
    refine Prod.ext ?_ rfl
    refine (inv_mul_eq_one.1 (hfree _ _ _ ((hinj L.2).ne (ρ.1.injective.ne
      (show (0 : Fin 4) ≠ 1 by decide))) ?_ ?_)).symm
    · rw [mul_smul, inv_smul_eq_iff]
      exact hfix 0 (Or.inl rfl)
    · rw [mul_smul, inv_smul_eq_iff]
      exact hfix 1 (Or.inr rfl)

/-- The labels of the lift system are those of the tetrahedra of the development. -/
theorem shape_liftSystem (h : T.IsOrientedIdeal)
    (hfree : ∀ (g : G) (p q : P), p ≠ q → g • p = p → g • q = q → g = 1) (hemb : Injective emb)
    (hmoeb : ∀ g : G, ∃ A : SL(2, ℂ), ∀ p, emb (g • p) = moebiusAtInfinity A (emb p))
    (hinj : ∀ t, Injective (D.vertex t))
    (him : ∀ t (π : Equiv.Perm (Fin 4)), Equiv.Perm.sign π = 1 →
      0 ≤ (edgeShape (emb ∘ D.vertex t ∘ π)).im) (t : T.Tet) (j : Fin 3) :
    (D.liftSystem h hfree hemb hmoeb hinj him).shape t j =
      edgeShape (emb ∘ D.vertex t ∘ typePerm j) := by
  set E := D.liftSystem h hfree hemb hmoeb hinj him with hE
  refine (E.edgeShape_eq (E.baseLift t) (1, t) (E.exists_lift t).choose_spec (typePerm j)).trans ?_
  exact congrArg edgeShape (funext fun a => congrArg emb (one_smul G _))

end Development

end SpineCalculus

end
