/-
Tests for the twists of representations along a simple loop.
-/
import Canon.AlgebraicGeometry.CharacterVariety.Basic
import Canon.Lemmas.SU2Rep.SU2
import Canon.Published2.GoldmanTwist
import Canon.Published2.SurfaceGroup.Handles
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# Tests for twists of representations

* A twisted representation is determined by the element with which one glues, and this element
  commutes with the holonomy along the loop.  Twists compose, conjugate representations have
  conjugate twists, and the Dehn twist is one of them.
* On a closed surface every representation has a twist along the standard loops and along the
  standard separating curves, for each element that commutes with the holonomy, and only one.
* The angle lies between `0` and `π`, its cosine is half the trace, and it does not depend on the
  orientation of the curve and on the base point.
* The circle with which one glues: every element of `SU(2)` that is not central lies on one, of
  period `1`.  The Hamiltonian flow of the trace runs through the same circle, slower by the sine of
  the angle.
-/

namespace Published2.GoldmanTwistSanity

open Matrix SU2Rep Published2.GoldmanTwist commutatorElement

variable {π G : Type*} [Group π] [Group G] {A B : Subgroup π} {α β : π} {ζ ζ' : G}
  {φ φ' φ'' : π →* G}

section Twist

/-- The values on the cut surface and on `β` determine the twisted representation. -/
theorem eq_of_isTwist (hA : A ⊔ Subgroup.zpowers β = ⊤) (h : IsTwist A β ζ φ φ')
    (h' : IsTwist A β ζ φ φ'') : φ' = φ'' := by
  have : A ⊔ Subgroup.zpowers β ≤ φ'.eqLocus φ'' := sup_le (fun y hy => (h.1 y hy).trans
    (h'.1 y hy).symm) (Subgroup.zpowers_le.2 (h.2.trans h'.2.symm))
  exact MonoidHom.ext fun y => this (hA ▸ Subgroup.mem_top y)

/-- The element with which one glues commutes with the holonomy along the loop, whose two sides
`α` and `β * α * β⁻¹` are loops of the cut surface. -/
theorem commute_of_isTwist (hα : α ∈ A) (hα' : β * α * β⁻¹ ∈ A) (h : IsTwist A β ζ φ φ') :
    Commute ζ (φ α) := by
  have h1 := h.1 _ hα'
  simp only [map_mul, map_inv, h.1 α hα, h.2] at h1
  have h2 : ζ * φ α * ζ⁻¹ = φ α := by
    have := congrArg (fun z => (φ β)⁻¹ * z * φ β) h1
    simpa [mul_assoc] using this
  exact mul_inv_eq_iff_eq_mul.1 h2

theorem commute_of_isSeparatingTwist (hA : α ∈ A) (hB : α ∈ B)
    (h : IsSeparatingTwist A B ζ φ φ') : Commute ζ (φ α) :=
  mul_inv_eq_iff_eq_mul.1 ((h.2 α hB).symm.trans (h.1 α hA))

/-- Twists compose, so that a one-parameter group of elements gives a flow. -/
theorem isTwist_mul (h : IsTwist A β ζ φ φ') (h' : IsTwist A β ζ' φ' φ'') :
    IsTwist A β (ζ * ζ') φ φ'' :=
  ⟨fun y hy => (h'.1 y hy).trans (h.1 y hy), by rw [h'.2, h.2, mul_assoc]⟩

theorem isTwist_one_iff (hA : A ⊔ Subgroup.zpowers β = ⊤) : IsTwist A β 1 φ φ' ↔ φ' = φ :=
  ⟨fun h => eq_of_isTwist hA h ⟨fun _ _ => rfl, (mul_one _).symm⟩, fun h => h ▸ ⟨fun _ _ => rfl,
    (mul_one _).symm⟩⟩

/-- Value.  The element with which one glues comes after the value at `β`. -/
theorem isTwist_zpowersHom (x z : Equiv.Perm (Fin 3)) :
    IsTwist ⊥ (Multiplicative.ofAdd 1) z (zpowersHom _ x) (zpowersHom _ (x * z)) :=
  ⟨fun y hy => by simp [Subgroup.mem_bot.1 hy], by simp⟩

/-- Value.  If all loops lie on the second piece, the representation is conjugated by the element
with which one glues. -/
theorem isSeparatingTwist_conj (z : Equiv.Perm (Fin 3)) :
    IsSeparatingTwist ⊥ ⊤ z (MonoidHom.id _) (MulAut.conj z).toMonoidHom :=
  ⟨fun y hy => by simp [Subgroup.mem_bot.1 hy], fun _ _ => rfl⟩

/-- Conjugate representations have conjugate twists. -/
theorem isTwist_conj (x : G) (h : IsTwist A β ζ φ φ') :
    IsTwist A β (x * ζ * x⁻¹) ((MulAut.conj x).toMonoidHom.comp φ)
      ((MulAut.conj x).toMonoidHom.comp φ') :=
  ⟨fun y hy => by simp [h.1 y hy], by simp [h.2]⟩

/-- The Dehn twist along the loop `α` is a twist, by the holonomy along `α`. -/
theorem isTwist_dehnTwist (τ : π →* π) (hτ : ∀ y ∈ A, τ y = y) (hβ : τ β = β * α) :
    IsTwist A β (φ α) φ (φ.comp τ) :=
  ⟨fun y hy => by simp [hτ y hy], by simp [hβ]⟩

end Twist

section Surface

variable {g : ℕ}

/-- The loops `a i` of the standard generators of the group of a closed surface. -/
abbrev a (i : Fin g) : SurfaceGroup g :=
  PresentedGroup.of (Sum.inl i)

/-- The loops `b i`; each crosses the loop `a i` once and none of the others. -/
abbrev b (i : Fin g) : SurfaceGroup g :=
  PresentedGroup.of (Sum.inr i)

theorem lift_relator (f : Fin g ⊕ Fin g → G) : FreeGroup.lift f (SurfaceGroup.relator g) =
    (List.ofFn fun j => ⁅f (Sum.inl j), f (Sum.inr j)⁆).prod := by
  simp [SurfaceGroup.relator, map_list_prod, List.map_ofFn, Function.comp_def,
    map_commutatorElement]

theorem prod_commutator (φ : SurfaceGroup g →* G) :
    (List.ofFn fun j => ⁅φ (a j), φ (b j)⁆).prod = 1 := by
  have h : PresentedGroup.mk {SurfaceGroup.relator g} (SurfaceGroup.relator g) = 1 :=
    PresentedGroup.one_of_mem (Set.mem_singleton _)
  have h2 : φ.comp (PresentedGroup.mk _) = FreeGroup.lift fun k => φ (PresentedGroup.of k) :=
    FreeGroup.ext_hom _ _ fun k => by simp [PresentedGroup.of]
  rw [← lift_relator (fun k => φ (PresentedGroup.of k)), ← h2, MonoidHom.comp_apply, h, map_one]

/-- A homomorphism given by its values at the standard generators. -/
theorem exists_hom {x y : Fin g → G} (h : (List.ofFn fun j => ⁅x j, y j⁆).prod = 1) :
    ∃ φ : SurfaceGroup g →* G, (∀ j, φ (a j) = x j) ∧ ∀ j, φ (b j) = y j := by
  have hr : ∀ r ∈ ({SurfaceGroup.relator g} : Set (FreeGroup (Fin g ⊕ Fin g))),
      FreeGroup.lift (Sum.elim x y) r = 1 := by
    rintro _ rfl
    exact (lift_relator _).trans h
  exact ⟨PresentedGroup.toGroup hr, fun j => PresentedGroup.toGroup.of hr,
    fun j => PresentedGroup.toGroup.of hr⟩

/-- The group of the surface cut open along the loop `a i`, with `a i` and `b i * a i * (b i)⁻¹` on
the two sides of the cut. -/
def cut (i : Fin g) : Subgroup (SurfaceGroup g) :=
  Subgroup.closure (Set.range a ∪ b '' {i}ᶜ ∪ {b i * a i * (b i)⁻¹})

/-- Example.  On a closed surface every representation can be twisted along `a i`, by each element
that commutes with its value there, in exactly one way. -/
theorem existsUnique_isTwist (i : Fin g) (φ : SurfaceGroup g →* G) (hζ : Commute ζ (φ (a i))) :
    ∃! φ', IsTwist (cut i) (b i) ζ φ φ' := by
  classical
  obtain ⟨φ', ha, hb⟩ := exists_hom (x := fun j => φ (a j))
    (y := Function.update (fun j => φ (b j)) i (φ (b i) * ζ)) <| by
      rw [← prod_commutator φ]
      congr 2
      funext j
      rcases eq_or_ne j i with rfl | hj
      · have h2 : ζ * (φ (a j))⁻¹ * ζ⁻¹ = (φ (a j))⁻¹ := by
          rw [(hζ.inv_right).eq, mul_inv_cancel_right]
        calc _ = φ (a j) * φ (b j) * (ζ * (φ (a j))⁻¹ * ζ⁻¹) * (φ (b j))⁻¹ := by
              simp [commutatorElement_def, mul_assoc]
          _ = _ := by rw [h2, commutatorElement_def]
      · simp [hj]
  have hbi : φ' (b i) = φ (b i) * ζ := (hb i).trans (Function.update_self ..)
  have hle : cut i ≤ φ'.eqLocus φ := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ((⟨j, rfl⟩ | ⟨j, hj, rfl⟩) | rfl)
    · exact ha j
    · exact (hb j).trans (Function.update_of_ne hj _ _)
    · have h2 : ζ * φ (a i) * ζ⁻¹ = φ (a i) := by rw [hζ.eq, mul_inv_cancel_right]
      change φ' _ = φ _
      simp only [map_mul, map_inv, hbi, ha, _root_.mul_inv_rev]
      calc _ = φ (b i) * (ζ * φ (a i) * ζ⁻¹) * (φ (b i))⁻¹ := by simp only [mul_assoc]
        _ = _ := by rw [h2]
  refine ⟨φ', ⟨fun y hy => hle hy, hbi⟩, fun ψ hψ =>
    eq_of_isTwist (top_le_iff.1 ?_) hψ ⟨fun y hy => hle hy, hbi⟩⟩
  rw [← PresentedGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨j | j, rfl⟩
  · exact Subgroup.mem_sup_left (Subgroup.subset_closure (.inl (.inl ⟨j, rfl⟩)))
  · rcases eq_or_ne j i with rfl | hj
    · exact Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    · exact Subgroup.mem_sup_left (Subgroup.subset_closure (.inl (.inr ⟨j, hj, rfl⟩)))

/-- Non-example.  The holonomy along the loop does not change, so the trivial representation has no
twist with the value `-1` at the loop. -/
theorem not_isTwist (i : Fin g) {φ' : SurfaceGroup g →* ℤˣ} (h : φ' (a i) = -1) (ζ : ℤˣ) :
    ¬ IsTwist (cut i) (b i) ζ 1 φ' := fun h' => by
  have := h'.1 (a i) (Subgroup.subset_closure (.inl (.inl ⟨i, rfl⟩)))
  rw [h, MonoidHom.one_apply] at this
  exact absurd this (by decide)

theorem map_handleWord (φ : SurfaceGroup g →* G) (l : List (Fin g)) :
    φ (PresentedGroup.mk _ (SurfaceGroup.handleWord l)) =
      (l.map fun j => ⁅φ (a j), φ (b j)⁆).prod := by
  rw [SurfaceGroup.handleWord, map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 2
  funext j
  simp [map_commutatorElement, PresentedGroup.of]

/-- Example.  The same along the curve that separates the first `h` handles from the others. -/
theorem existsUnique_isSeparatingTwist (h : ℕ) (φ : SurfaceGroup g →* G)
    (hζ : Commute ζ (φ (PresentedGroup.mk _ (SurfaceGroup.separatingWord g h)))) :
    ∃! φ', IsSeparatingTwist (Subgroup.closure {y | ∃ j : Fin g, j.1 < h ∧ (y = a j ∨ y = b j)})
      (Subgroup.closure {y | ∃ j : Fin g, h ≤ j.1 ∧ (y = a j ∨ y = b j)}) ζ φ φ' := by
  have hl : ∀ j ∈ (List.finRange g).take h, j.1 < h := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := List.mem_take_iff_getElem.1 hj
    simp at hk ⊢
    exact hk.1
  have hr : ∀ j ∈ (List.finRange g).drop h, h ≤ j.1 := fun j hj => by
    obtain ⟨k, hk, rfl⟩ := List.mem_drop_iff_getElem.1 hj
    simp
  have h1 := prod_commutator φ
  rw [List.ofFn_eq_map, ← List.take_append_drop h (List.finRange g), List.map_append,
    List.prod_append, ← map_handleWord, ← SurfaceGroup.separatingWord] at h1
  obtain ⟨φ', ha, hb⟩ := exists_hom (x := fun j => if j.1 < h then φ (a j) else ζ * φ (a j) * ζ⁻¹)
    (y := fun j => if j.1 < h then φ (b j) else ζ * φ (b j) * ζ⁻¹) <| by
      rw [List.ofFn_eq_map, ← List.take_append_drop h (List.finRange g), List.map_append,
        List.prod_append, List.map_congr_left (g := fun j => ⁅φ (a j), φ (b j)⁆) fun j hj => by
          simp [hl j hj], ← map_handleWord, ← SurfaceGroup.separatingWord,
        List.map_congr_left (g := MulAut.conj ζ ∘ fun j => ⁅φ (a j), φ (b j)⁆) fun j hj => by
          simp [(hr j hj).not_gt, commutatorElement_def, mul_assoc], ← List.map_map,
        ← map_list_prod, eq_inv_of_mul_eq_one_right h1, MulAut.conj_apply, (hζ.inv_right).eq,
        mul_inv_cancel_right, mul_inv_cancel]
  have hA : Subgroup.closure {y | ∃ j : Fin g, j.1 < h ∧ (y = a j ∨ y = b j)} ≤
      φ'.eqLocus φ := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨j, hj, rfl | rfl⟩
    exacts [(ha j).trans (if_pos hj), (hb j).trans (if_pos hj)]
  have hB : Subgroup.closure {y | ∃ j : Fin g, h ≤ j.1 ∧ (y = a j ∨ y = b j)} ≤
      φ'.eqLocus ((MulAut.conj ζ).toMonoidHom.comp φ) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro _ ⟨j, hj, rfl | rfl⟩
    exacts [(ha j).trans (if_neg hj.not_gt), (hb j).trans (if_neg hj.not_gt)]
  refine ⟨φ', ⟨fun y hy => hA hy, fun y hy => hB hy⟩, fun ψ hψ => PresentedGroup.ext ?_⟩
  have key : ∀ (j : Fin g) (y : SurfaceGroup g), y = a j ∨ y = b j → ψ y = φ' y := by
    intro j y hy
    rcases lt_or_ge j.1 h with hj | hj
    · have := Subgroup.subset_closure (k := {y | ∃ j : Fin g, j.1 < h ∧ (y = a j ∨ y = b j)})
        ⟨j, hj, hy⟩
      exact (hψ.1 y this).trans (hA this).symm
    · have := Subgroup.subset_closure (k := {y | ∃ j : Fin g, h ≤ j.1 ∧ (y = a j ∨ y = b j)})
        ⟨j, hj, hy⟩
      exact (hψ.2 y this).trans (hB this).symm
  rintro (j | j)
  exacts [key j _ (.inl rfl), key j _ (.inr rfl)]

end Surface

section Angle

variable {Γ : Type*} [Group Γ]

theorem abs_trace_le (γ : Γ) (x : RepSpace Γ) : |RepSpace.trace γ x / 2| ≤ 1 := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  change |(ρ γ).1.trace.re / 2| ≤ 1
  rw [trace_su2, Complex.ofReal_re, mul_div_cancel_left₀ _ two_ne_zero]
  exact abs_le_one_iff_mul_self_le_one.2 (by nlinarith [re_sq_le_one (ρ γ)])

/-- The angle lies between `0` and `π`, and its cosine is half the trace. -/
theorem angle_eq_iff {γ : Γ} {x : RepSpace Γ} {a : ℝ} :
    angle γ x = a ↔ a ∈ Set.Icc 0 Real.pi ∧ 2 * Real.cos a = RepSpace.trace γ x := by
  have h := abs_le.1 (abs_trace_le γ x)
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · rintro rfl
    refine ⟨⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_⟩
    rw [angle, Real.cos_arccos h.1 h.2, mul_div_cancel₀ _ two_ne_zero]
  · rw [angle, ← h2, mul_div_cancel_left₀ _ two_ne_zero, Real.arccos_cos h1.1 h1.2]

/-- The sine of the angle. -/
theorem sin_angle (γ : Γ) (x : RepSpace Γ) :
    Real.sin (angle γ x) = √(1 - (RepSpace.trace γ x / 2) ^ 2) :=
  Real.sin_arccos _

/-- The angle does not depend on the orientation of the curve nor on its base point. -/
theorem angle_inv (γ : Γ) (x : RepSpace Γ) : angle γ⁻¹ x = angle γ x := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  change Real.arccos ((ρ γ⁻¹).1.trace.re / 2) = Real.arccos ((ρ γ).1.trace.re / 2)
  rw [map_inv, trace_su2, trace_su2, coe_inv_su2]
  simp

theorem angle_conj (γ δ : Γ) (x : RepSpace Γ) : angle (δ * γ * δ⁻¹) x = angle γ x := by
  obtain ⟨ρ, rfl⟩ := Quotient.mk_surjective x
  change Real.arccos ((ρ (δ * γ * δ⁻¹)).1.trace.re / 2) = Real.arccos ((ρ γ).1.trace.re / 2)
  rw [map_mul, map_mul, map_inv]
  change Real.arccos (((ρ δ).1 * (ρ γ).1 * (ρ δ)⁻¹.1).trace.re / 2) = _
  rw [trace_mul_cycle, show (ρ δ)⁻¹.1 * (ρ δ).1 = ((ρ δ)⁻¹ * ρ δ).1 from rfl, inv_mul_cancel]
  congr 3
  exact congrArg Matrix.trace (one_mul _)

/-- Value.  The angle is zero at the unit element. -/
theorem angle_one : angle (1 : Multiplicative ℤ) (RepSpace.mk 1) = 0 := by
  refine angle_eq_iff.2 ⟨⟨le_rfl, Real.pi_pos.le⟩, ?_⟩
  change _ = (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re
  simp

/-- Example.  The angle of a diagonal matrix. -/
theorem angle_diagonal {γ : Γ} {ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ} {a : ℝ}
    (ha : a ∈ Set.Icc 0 Real.pi)
    (h : (ρ γ).1 = diagonal ![Complex.exp (a * Complex.I), Complex.exp (-a * Complex.I)]) :
    angle γ (RepSpace.mk ρ) = a := by
  refine angle_eq_iff.2 ⟨ha, ?_⟩
  change _ = (ρ γ).1.trace.re
  rw [h, trace_diagonal]
  simp [Complex.exp_re]
  ring

end Angle

section Circle

variable {t t' : ℝ} {h r r' : specialUnitaryGroup (Fin 2) ℂ}

theorem trace_div_two (h : specialUnitaryGroup (Fin 2) ℂ) : h.1.trace.re / 2 = (h.1 0 0).re := by
  rw [trace_su2, Complex.ofReal_re]
  ring

theorem one_sub_sq_pos (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :
    0 < 1 - (h.1 0 0).re ^ 2 := by
  refine lt_of_le_of_ne (sub_nonneg.2 (re_sq_le_one h)) fun h1 => hh ?_
  obtain ⟨h11, h10, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff h.1).1 h.2
  have hn' : (h.1 0 0).re ^ 2 + (h.1 0 0).im ^ 2 + ((h.1 0 1).re ^ 2 + (h.1 0 1).im ^ 2) = 1 := by
    have : Complex.normSq (h.1 0 0) + Complex.normSq (h.1 0 1) = 1 := by exact_mod_cast hn
    simpa [Complex.normSq_apply, sq] using this
  have hi : (h.1 0 0).im = 0 := by nlinarith [sq_nonneg (h.1 0 1).re, sq_nonneg (h.1 0 1).im]
  have hr : (h.1 0 1).re = 0 := by nlinarith [sq_nonneg (h.1 0 0).im, sq_nonneg (h.1 0 1).im]
  have hj : (h.1 0 1).im = 0 := by nlinarith [sq_nonneg (h.1 0 0).im, sq_nonneg (h.1 0 1).re]
  have h01 : h.1 0 1 = 0 := Complex.ext hr hj
  have hc : star (h.1 0 0) = h.1 0 0 := Complex.ext rfl (by simp [hi])
  have hs : h.1 = h.1 0 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h11, h10, h01]
    exact hc
  refine Subgroup.mem_center_iff.2 fun k => Subtype.ext ?_
  change k.1 * h.1 = h.1 * k.1
  rw [hs]
  simp

/-- The cosine and the sine of the angle. -/
theorem exp_arccos (s : ℤˣ) (h : specialUnitaryGroup (Fin 2) ℂ) :
    Complex.exp (s * Real.arccos (h.1.trace.re / 2) * Complex.I) =
      (h.1 0 0).re + s * √(1 - (h.1 0 0).re ^ 2) * Complex.I := by
  have h1 := re_sq_le_one h
  have h2 : -1 ≤ (h.1 0 0).re := by nlinarith
  have h3 : (h.1 0 0).re ≤ 1 := by nlinarith
  rw [trace_div_two, Complex.exp_mul_I]
  rcases Int.units_eq_one_or s with rfl | rfl
  · simp only [Units.val_one, Int.cast_one, one_mul, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos h2 h3, Real.sin_arccos]
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_arccos h2 h3, Real.sin_arccos]

/-- The square of the traceless part of an element of `SU(2)`. -/
theorem traceless_mulVec (h : specialUnitaryGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) :
    (h.1 - ((h.1 0 0).re : ℂ) • 1) *ᵥ ((h.1 - ((h.1 0 0).re : ℂ) • 1) *ᵥ v) =
      -(√(1 - (h.1 0 0).re ^ 2) : ℂ) ^ 2 • v := by
  have hs : (√(1 - (h.1 0 0).re ^ 2) : ℂ) ^ 2 = 1 - ((h.1 0 0).re : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (sub_nonneg.2 (re_sq_le_one h))
  have h2 : (h.1 - ((h.1 0 0).re : ℂ) • 1) * (h.1 - ((h.1 0 0).re : ℂ) • 1) =
      -(√(1 - (h.1 0 0).re ^ 2) : ℂ) ^ 2 • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hs, sub_mul, mul_sub, mul_sub, su2_mul_self]
    simp only [Complex.ofReal_mul, Complex.ofReal_ofNat, mul_smul_comm, smul_mul_assoc, mul_one,
      one_mul]
    module
  rw [mulVec_mulVec, h2, smul_mulVec, one_mulVec]

/-- Value.  The elements of the circle through `h`. -/
theorem isCircleElement_iff (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :
    IsCircleElement t h r ↔
      r.1 = (Real.cos (2 * Real.pi * t) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (Real.sin (2 * Real.pi * t) / √(1 - (h.1 0 0).re ^ 2) : ℂ) •
          (h.1 - ((h.1 0 0).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have hs : (√(1 - (h.1 0 0).re ^ 2) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.2 (one_sub_sq_pos hh)).ne'
  have hN := traceless_mulVec h
  have hv : ∀ v, h.1 *ᵥ v = (h.1 - ((h.1 0 0).re : ℂ) • 1) *ᵥ v + ((h.1 0 0).re : ℂ) • v :=
    fun v => by rw [sub_mulVec, smul_mulVec, one_mulVec, sub_add_cancel]
  have he : ∀ s : ℤˣ, Complex.exp (s * (2 * Real.pi * t) * Complex.I) =
      Real.cos (2 * Real.pi * t) + s * Real.sin (2 * Real.pi * t) * Complex.I := fun s => by
    rw [Complex.exp_mul_I]
    rcases Int.units_eq_one_or s with rfl | rfl <;> simp
  generalize h.1 - ((h.1 0 0).re : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = N at hN hv ⊢
  simp only [IsCircleElement, exp_arccos, he]
  generalize (√(1 - (h.1 0 0).re ^ 2) : ℂ) = s at hs hN ⊢
  constructor
  · rintro ⟨-, H⟩
    have hr : ∀ (e : ℤˣ) (v : Fin 2 → ℂ), r.1 *ᵥ (N *ᵥ v + (e * s * Complex.I) • v) =
        (Real.cos (2 * Real.pi * t) + e * Real.sin (2 * Real.pi * t) * Complex.I : ℂ) •
          (N *ᵥ v + (e * s * Complex.I) • v) := fun e v => by
      have h2 : ((e : ℤ) : ℂ) ^ 2 = 1 := by
        rcases Int.units_eq_one_or e with rfl | rfl <;> simp
      refine H e _ ?_
      rw [hv, mulVec_add, hN, mulVec_smul]
      have h3 : -s ^ 2 = (e * s * Complex.I) * (e * s * Complex.I) := by
        linear_combination (-s ^ 2 * Complex.I ^ 2) * h2 - s ^ 2 * Complex.I_sq
      rw [h3]
      module
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    have h1 := hr 1 v
    have h2 := hr (-1) v
    rw [mulVec_add, mulVec_smul] at h1 h2
    simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_mul] at h1 h2
    have h3 : (2 * s * Complex.I) • r.1 *ᵥ v = (2 * s * Complex.I) •
        ((Real.cos (2 * Real.pi * t) : ℂ) • v + (Real.sin (2 * Real.pi * t) / s : ℂ) • N *ᵥ v) := by
      have h4 : 2 * s * Complex.I * (Real.sin (2 * Real.pi * t) / s) =
          2 * Real.sin (2 * Real.pi * t) * Complex.I := by field_simp
      calc (2 * s * Complex.I) • r.1 *ᵥ v = r.1 *ᵥ (N *ᵥ v) + (s * Complex.I) • r.1 *ᵥ v -
            (r.1 *ᵥ (N *ᵥ v) + (-(s * Complex.I)) • r.1 *ᵥ v) := by module
        _ = _ := by
          rw [h1, h2, smul_add (2 * s * Complex.I), smul_smul (2 * s * Complex.I),
            smul_smul (2 * s * Complex.I), h4]
          module
    rw [toLin'_apply, toLin'_apply, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
    exact smul_right_injective _ (by simp [hs]) h3
  · intro hr
    refine ⟨hh, fun e v H => ?_⟩
    have h1 : N *ᵥ v = (e * s * Complex.I) • v := by
      rw [hv, add_smul, add_comm] at H
      exact add_left_cancel H
    rw [hr, add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h1, smul_smul, ← add_smul]
    congr 2
    field_simp

/-- Every element that is not central lies on exactly one circle. -/
theorem existsUnique_isCircleElement
    (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) (t : ℝ) :
    ∃! r, IsCircleElement t h r := by
  obtain ⟨h11, h10, hn⟩ := (mem_specialUnitaryGroup_fin_two_iff h.1).1 h.2
  have hp := one_sub_sq_pos hh
  have hs := (Real.sqrt_pos.2 hp).ne'
  have hq := Real.sq_sqrt hp.le
  have hcs := Real.cos_sq_add_sin_sq (2 * Real.pi * t)
  refine ⟨⟨_, (mem_specialUnitaryGroup_fin_two_iff _).2 ?_⟩, (isCircleElement_iff hh).2 rfl,
    fun r hr => Subtype.ext ((isCircleElement_iff hh).1 hr)⟩
  generalize Real.cos (2 * Real.pi * t) = c at hcs ⊢
  generalize Real.sin (2 * Real.pi * t) = d at hcs ⊢
  refine ⟨by simp [h11], by simp [h10], ?_⟩
  have hn' : (h.1 0 0).re ^ 2 + (h.1 0 0).im ^ 2 +
      ((h.1 0 1).re ^ 2 + (h.1 0 1).im ^ 2) = 1 := by
    have : Complex.normSq (h.1 0 0) + Complex.normSq (h.1 0 1) = 1 := by exact_mod_cast hn
    simpa [Complex.normSq_apply, sq] using this
  generalize √(1 - (h.1 0 0).re ^ 2) = s at hs hq ⊢
  rw [← Complex.ofReal_add, ← Complex.ofReal_one]
  congr 1
  have hd : (d / s) ^ 2 * s ^ 2 = d ^ 2 := by field_simp
  simp only [Complex.normSq_apply]
  simp
  linear_combination (d / s) ^ 2 * hn' - (d / s) ^ 2 * hq + hd + hcs

/-- Non-example.  After a quarter of the period the circle is not back at `1`. -/
theorem not_isCircleElement_one (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :
    ¬ IsCircleElement (1 / 4) h 1 := fun h1 => by
  have h2 := congrArg Matrix.trace ((isCircleElement_iff hh).1 h1)
  rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two, trace_add, trace_smul,
    trace_smul, trace_sub, trace_su2 h] at h2
  simp [mul_comm] at h2

/-- The element `h` lies on its circle, at the time `a / 2 π` for its angle `a`. -/
theorem isCircleElement_self (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) :
    IsCircleElement (Real.arccos (h.1.trace.re / 2) / (2 * Real.pi)) h h :=
  ⟨hh, fun s v hv => by
    rw [hv]
    congr 3
    push_cast
    field_simp⟩

/-- The circle acts with the period `1`. -/
theorem isCircleElement_add_one_iff : IsCircleElement (t + 1) h r ↔ IsCircleElement t h r := by
  have he : ∀ s : ℤˣ, Complex.exp (s * (2 * Real.pi * (t + 1 : ℝ)) * Complex.I) =
      Complex.exp (s * (2 * Real.pi * t) * Complex.I) := fun s => by
    rw [Complex.exp_eq_exp_iff_exists_int]
    exact ⟨s, by push_cast; ring⟩
  simp only [IsCircleElement, he]

/-- It is a group action. -/
theorem isCircleElement_mul (hr : IsCircleElement t h r) (hr' : IsCircleElement t' h r') :
    IsCircleElement (t + t') h (r * r') :=
  ⟨hr.1, fun s v hv => by
    change (r.1 * r'.1) *ᵥ v = _
    rw [← mulVec_mulVec, hr'.2 s v hv, mulVec_smul, hr.2 s v hv, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring⟩

/-- Example.  Diagonal matrices. -/
theorem isCircleElement_diagonal {a : ℝ} (ha : a ∈ Set.Ioo 0 Real.pi)
    (hh : h.1 = diagonal ![Complex.exp (a * Complex.I), Complex.exp (-a * Complex.I)])
    (hr : r.1 = diagonal ![Complex.exp (2 * Real.pi * t * Complex.I),
      Complex.exp (-(2 * Real.pi * t) * Complex.I)]) : IsCircleElement t h r := by
  have hne : Complex.exp (a * Complex.I) ≠ Complex.exp (-a * Complex.I) := fun h0 => by
    have := congrArg Complex.im h0
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im,
      Real.sin_neg] at this
    linarith [Real.sin_pos_of_mem_Ioo ha]
  have ht : h.1.trace.re / 2 = Real.cos a := by
    rw [hh, trace_diagonal]
    simp [Complex.exp_re]
  refine ⟨fun hc => hne ?_, fun s v hv => ?_⟩
  · have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.1 hc (su2Mk 0 1 (by simp)))
    have h2 : (su2Mk 0 1 (by simp)).1 * h.1 = h.1 * (su2Mk 0 1 (by simp)).1 := h1
    have h3 := congrFun (congrFun h2 0) 1
    rw [hh] at h3
    simpa [su2Mk, mul_apply, Fin.sum_univ_two] using h3.symm
  · rw [ht, Real.arccos_cos ha.1.le ha.2.le, hh] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    rw [mulVec_diagonal] at h0 h1
    have hz : ∀ {x y z : ℂ}, x ≠ y → x * z = y * z → z = 0 := fun hxy h =>
      (mul_eq_mul_right_iff.1 h).resolve_left hxy
    ext i
    rw [hr, mulVec_diagonal]
    rcases Int.units_eq_one_or s with rfl | rfl <;> fin_cases i
    · simp
    · simp [hz hne.symm (by simpa using h1)]
    · simp [hz hne (by simpa using h0)]
    · simp

open scoped Matrix.Norms.Operator in
theorem exp_mulVec {M : Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ} {v : Fin 2 → ℂ} (h : M *ᵥ v = z • v) :
    NormedSpace.exp M *ᵥ v = Complex.exp z • v := by
  have hp : ∀ n : ℕ, M ^ n *ᵥ v = z ^ n • v := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, ← mulVec_mulVec, h, mulVec_smul, ih, smul_smul, pow_succ, mul_comm]
  have h1 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) M).map
    (LinearMap.toAddMonoidHom ((Matrix.mulVecBilin ℂ ℂ).flip v)) (by
      exact LinearMap.continuous_of_finiteDimensional _)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) z).smul_const v
  rw [Complex.exp_eq_exp_ℂ]
  refine h1.unique (h2.congr_fun fun n => ?_)
  simp [hp, smul_smul]

/-- The twist flow of the trace, with the elements `exp (u F(h))` for its variation
`F(h) = (h - h⁻¹) / 2`, runs through the circle with the sine of the angle as its speed. -/
theorem isCircleElement_exp (hh : h ∉ Subgroup.center (specialUnitaryGroup (Fin 2) ℂ)) (u : ℝ)
    (hr : r.1 = NormedSpace.exp ((u / 2 : ℂ) • (h.1 - (h⁻¹).1))) :
    IsCircleElement (u * Real.sin (Real.arccos (h.1.trace.re / 2)) / (2 * Real.pi)) h r := by
  refine ⟨hh, fun s v hv => ?_⟩
  generalize Real.arccos (h.1.trace.re / 2) = a at hv ⊢
  have hi : (h⁻¹).1 *ᵥ v = Complex.exp (-(s * a * Complex.I)) • v := by
    have h1 : (h⁻¹).1 *ᵥ (h.1 *ᵥ v) = v := by
      rw [mulVec_mulVec, show (h⁻¹).1 * h.1 = (h⁻¹ * h).1 from rfl, inv_mul_cancel]
      exact one_mulVec v
    rw [hv, mulVec_smul] at h1
    rw [Complex.exp_neg, eq_inv_smul_iff₀ (Complex.exp_ne_zero _), h1]
  rw [hr]
  refine (exp_mulVec (z := s * (u * Real.sin a) * Complex.I) ?_).trans ?_
  · rw [smul_mulVec, sub_mulVec, hv, hi, ← sub_smul, smul_smul]
    congr 1
    rw [← neg_mul, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    rcases Int.units_eq_one_or s with rfl | rfl
    · simp
      ring
    · simp
      ring
  · congr 2
    push_cast
    field_simp

end Circle

end Published2.GoldmanTwistSanity
