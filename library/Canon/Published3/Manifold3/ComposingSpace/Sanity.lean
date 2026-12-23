import Canon.Lemmas.Brouwer.FixedPoint
import Canon.Lemmas.Links3.Manifold3.DrillingEmbedding
import Canon.Lemmas.Links3.Manifold3.GreatCircleCoordinates
import Canon.Lemmas.Links3.Manifold3.HoledSolidTorus
import Canon.Published3.Manifold3.ComposingSpace

/-!
# Tests for `Canon.Published3.Manifold3.ComposingSpace`

* The solid torus around a great circle of the 3-sphere, less `n` parallels of its core, is a
  composing space with `n` holes.  More generally, drilling a composing space along a fibre adds a
  hole.
* A composing space is homeomorphic to the product of the circle and the plane without `n` points,
  and it has `n + 1` ends.
* The complement of a great circle is no composing space if its end begins with the direction of
  this circle.
-/

namespace Published3.ComposingSpaceSanity

open Filter Set TorusEndedManifold
open scoped Manifold ContDiff Topology

universe u v

/-! ### Examples -/

/-- The solid torus around a great circle of the 3-sphere, less `n` parallels of its core, is a
composing space with `n` holes. -/
theorem nonempty_composingSpace_holedSolidTorus (n : ℕ) :
    Nonempty ((holedSolidTorus n).ComposingSpace n) := ⟨{
  hole := ⟨fun j => (j : ℕ), fun i j h => Fin.ext (Nat.cast_injective h)⟩
  coord := HoledSolidTorus.coord
  injective_coord := HoledSolidTorus.coord_injective
  isLocalDiffeomorph_coord := HoledSolidTorus.isLocalDiffeomorph_coord
  range_coord := HoledSolidTorus.range_coord
  endEquiv := .refl _
  coord_outerEnd := ⟨_, HoledSolidTorus.tendsto_radius_none (n := n), fun u v t =>
    (HoledSolidTorus.coord_torusEnd none u v t).trans (by rw [HoledSolidTorus.centre]; simp)⟩
  coord_holeEnd j := ⟨_, HoledSolidTorus.tendsto_radius_some j,
    HoledSolidTorus.coord_torusEnd (some j)⟩ }⟩

/-! ### Properties -/

section Properties

variable {κ : Type v} {E : TorusEndedManifold.{u} κ} {n : ℕ}

/-- A composing space with `n` holes has `n + 1` ends. -/
theorem natCard_ends (C : E.ComposingSpace n) : Nat.card κ = n + 1 := by
  rw [← Nat.card_congr C.endEquiv, Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_fin]

/-- It is the product of the circle and the plane without `n` different points. -/
theorem exists_homeomorph (C : E.ComposingSpace n) : ∃ a : Fin n → ℂ, Function.Injective a ∧
    Nonempty (E.carrier ≃ₜ Circle × {z : ℂ // ∀ j, z ≠ a j}) := by
  have hC := C.isLocalDiffeomorph_coord.isLocalHomeomorph.isOpenEmbedding_of_injective
    C.injective_coord
  refine ⟨C.hole, C.hole.injective, ⟨hC.isEmbedding.toHomeomorph.trans
    ((Homeomorph.setCongr C.range_coord).trans ?_)⟩⟩
  exact
    { toFun x := (x.1.1, ⟨x.1.2, x.2⟩)
      invFun y := ⟨(y.1, y.2.1), y.2.2⟩
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }

/-- The end at a hole converges to the circle over it. -/
theorem tendsto_coord_torusEnd (C : E.ComposingSpace n) (j : Fin n) (u v : Circle) :
    Tendsto (fun t => C.coord (E.torusEnd (C.endEquiv (some j)) ((u, v), t))) atTop
      (𝓝 (u, C.hole j)) := by
  obtain ⟨r, hr, h⟩ := C.coord_holeEnd j
  refine (tendsto_const_nhds.prodMk_nhds ?_).congr fun t => (h u v t).symm
  simpa using ((hr.mono_right nhdsWithin_le_nhds).smul_const (v : ℂ)).const_add (C.hole j)

/-- The ends of a composing space with one more hole. -/
def addEnd (e : Option (Fin n) ≃ κ) : Option (Fin (n + 1)) ≃ Fin 1 ⊕ κ where
  toFun
    | none => .inr (e none)
    | some j => Fin.cases (.inl 0) (fun j => .inr (e (some j))) j
  invFun
    | .inl _ => some 0
    | .inr k => (e.symm k).map Fin.succ
  left_inv
    | none => by simp
    | some j => by
      cases j using Fin.cases <;> simp
  right_inv
    | .inl i => congrArg Sum.inl (Subsingleton.elim _ _)
    | .inr k => by
      obtain ⟨x, rfl⟩ := e.surjective k
      cases x <;> simp

/-- Drilling a composing space along a fibre, with a tube along the product, adds a hole. -/
theorem nonempty_composingSpace_drill (C : E.ComposingSpace n) (F : E.FramedLink 1) (c : ℂ)
    (ρ : ℝ → ℝ) (hρ : ∀ s, 0 < ρ s)
    (hF : ∀ t w, C.coord (F.tube 0 (t, w)) = (Circle.exp t, c + ρ ‖w‖ • w)) :
    Nonempty (F.drill.ComposingSpace (n + 1)) := by
  have hc : ∀ t, C.coord (F.link 0 t) = (Circle.exp t, c) := fun t => by
    rw [← F.tube.core, hF, smul_zero, add_zero]
  have hmem : ∀ x : E.carrier, x ∈ F.link.complement ↔ (C.coord x).2 ≠ c := fun x => by
    rw [Knot.Link.mem_complement, Fin.forall_fin_one]
    refine ⟨fun h hx => h (C.coord x).1.1.arg (C.injective_coord ?_), fun h t ht => h ?_⟩
    · rw [hc, Circle.exp_arg, ← hx]
    · rw [← ht, hc]
  have hhole : c ∉ range C.hole := by
    rintro ⟨j, hj⟩
    have h : C.coord (F.link 0 0) ∈ range C.coord := mem_range_self _
    rw [C.range_coord, hc] at h
    exact h j hj.symm
  have hlift : Tendsto (fun t => F.height + Real.exp t) atTop atTop :=
    tendsto_atTop_add_const_left _ _ Real.tendsto_exp_atTop
  refine ⟨{
    hole := ⟨Fin.cons c C.hole, Fin.cons_injective_iff.2 ⟨hhole, C.hole.injective⟩⟩
    coord := fun y => C.coord (F.incl y)
    injective_coord := C.injective_coord.comp Subtype.val_injective
    isLocalDiffeomorph_coord := fun y =>
      (F.isLocalDiffeomorph_incl y).comp _ _ (C.isLocalDiffeomorph_coord _)
    range_coord := ?_
    endEquiv := addEnd C.endEquiv
    coord_outerEnd :=
      let ⟨_, hr, h⟩ := C.coord_outerEnd
      ⟨_, hr.comp hlift, fun u v _ => h u v _⟩
    coord_holeEnd := Fin.cases ?_ fun j =>
      let ⟨_, hr, h⟩ := C.coord_holeEnd j
      ⟨_, hr.comp hlift, fun u v _ => h u v _⟩ }⟩
  · ext x
    simp only [mem_ofPred_eq, Fin.forall_fin_succ]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨(hmem _).1 y.2, C.range_coord.le (mem_range_self _)⟩
    · rintro ⟨h0, h⟩
      obtain ⟨z, rfl⟩ := C.range_coord.ge h
      exact ⟨⟨z, (hmem z).2 h0⟩, rfl⟩
  · have hpos : ∀ t, 0 < ρ (Real.exp (-t)) * Real.exp (-t) := fun t =>
      mul_pos (hρ _) (Real.exp_pos _)
    refine ⟨_, Tendsto.comp (g := fun t => ρ (Real.exp (-t)) * Real.exp (-t))
      (tendsto_nhdsWithin_iff.2 ⟨?_, .of_forall hpos⟩) hlift, fun u v t => ?_⟩
    · have hcont : Continuous fun s : ℝ => ‖(C.coord (F.tube 0 (0, s))).2 - c‖ := by
        have h1 := C.isLocalDiffeomorph_coord.contMDiff.continuous
        have h2 := F.tube.continuous 0
        fun_prop
      have h := (hcont.tendsto 0).comp Real.tendsto_exp_neg_atTop_nhds_zero
      simp only [hF, Complex.ofReal_zero, smul_zero, add_zero, sub_self, norm_zero] at h
      refine h.congr fun t => ?_
      have ht := Real.exp_pos (-t)
      simp [abs_of_pos (hρ _), abs_of_pos ht]
    · refine (hF _ _).trans ?_
      rw [Circle.exp_arg, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
        (Real.exp_pos _).le, smul_smul]
      rfl

end Properties

/-! ### What is no composing space -/

/-- The complement of a great circle, whose end begins with the direction of this circle, is not a
composing space: this direction bounds a disc, and the circle factor does not. -/
theorem isEmpty_composingSpace_greatCircleComplement :
    IsEmpty (greatCircleComplement.ComposingSpace 0) := by
  refine ⟨fun C => ?_⟩
  obtain ⟨r, -, h⟩ := C.coord_outerEnd
  let D (z : ℂ) : greatCircleComplement.carrier :=
    (⟨Kirby.swapDiffeomorph (Knot.SphereTube.tube 0 0 (0, z)), by
      rw [CliffordSplitting.mem_complement_iff, CliffordSplitting.wCoord_swap]
      refine (Knot.SphereTube.zCoord_tubeFun 0 (0, z)).trans_ne
        (mul_ne_zero ?_ (Complex.exp_ne_zero _))
      exact Complex.ofReal_ne_zero.2 (inv_ne_zero (Knot.SphereTube.rho_pos _).ne')⟩ :
      Knot.SphereTube.greatCircle.complement)
  have hD : Continuous D := (Kirby.swapDiffeomorph.continuous.comp
    (((Knot.SphereTube.tube 0).continuous 0).comp (.prodMk_right 0))).subtype_mk _
  have hD' : ∀ v : Circle, D v = greatCircleComplement.torusEnd () ((v, 1), 0) := fun v => by
    refine Subtype.ext (Eq.trans ?_ (CliffordSplitting.swap_puncture (v, 1) 0))
    refine congrArg Kirby.swapDiffeomorph ?_
    rw [Prod.swap_prod_mk, greatCirclePuncture]
    simp
  refine Brouwer.not_exists_retraction (E := ℂ) (r := fun z => ((C.coord (D z)).1 : ℂ)) ?_
    (fun z _ => Circle.norm_coe _) fun z hz => ?_
  · exact (continuous_subtype_val.comp (continuous_fst.comp
      (C.isLocalDiffeomorph_coord.contMDiff.continuous.comp hD))).continuousOn
  · obtain ⟨v, rfl⟩ : ∃ v : Circle, (v : ℂ) = z := ⟨⟨z, mem_sphere_zero_iff_norm.2 hz⟩, rfl⟩
    rw [hD', ← Subsingleton.elim (C.endEquiv none) (), h]

end Published3.ComposingSpaceSanity
