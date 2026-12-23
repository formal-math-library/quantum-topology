import Canon.Skein.Teichmuller.FockGoncharov.PositiveTriangulation
import Canon.Skein.Teichmuller.FockGoncharov.TotalPositivity.Sanity

noncomputable section
open MulAction Matrix Matrix.SpecialLinearGroup Positive

namespace PositiveTriangulationSanity

/-- The positive function `(1, 2)` on `Fin 2`. -/
def f12 : Fin 2 → {x : ℝ // 0 < x} := ![⟨1, one_pos⟩, ⟨2, two_pos⟩]

/-- On a point, `Pℝ₊^X` is the trivial group (every positive function is constant).
Catalogue: qt-def-positive-reals-and-spaces-of-positive-functions. -/
theorem projFunctions_unit_subsingleton : Subsingleton (ProjFunctions Unit) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective b
  rw [QuotientGroup.eq]
  exact ⟨(f⁻¹ * g) (), funext fun _ => rfl⟩

/-- On `Fin 2`, the projective coordinate ratio `x₀ / x₁` of `[(1, 2)]` is `1 / 2`.
Catalogue: qt-not-coordinate-function-and-projective-coordinate-function. -/
theorem coordinateRatio_f12 :
    ((ProjFunctions.coordinateRatio (0 : Fin 2) 1 (QuotientGroup.mk f12) :
      {r : ℝ // 0 < r}) : ℝ) = 1 / 2 := by
  simp [ProjFunctions.coordinateRatio, f12, div_eq_mul_inv, Positive.val_mul]

/-- The ratio `x₀ / x₁` is not the trivial function on `Pℝ₊^{Fin 2}`.
Catalogue: qt-not-coordinate-function-and-projective-coordinate-function. -/
theorem coordinateRatio_ne_one : ProjFunctions.coordinateRatio (0 : Fin 2) 1 ≠ 1 := by
  intro h
  have := coordinateRatio_f12
  rw [h, MonoidHom.one_apply, Positive.val_one] at this
  norm_num at this

/-- Degenerate case: the ratio `x / x` is the trivial homomorphism, `[f] ↦ f(x)/f(x) = 1`.
Catalogue: qt-not-coordinate-function-and-projective-coordinate-function. -/
theorem coordinateRatio_self {X : Type*} (x : X) : ProjFunctions.coordinateRatio x x = 1 := by
  refine MonoidHom.ext fun a => ?_
  obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective a
  simp only [ProjFunctions.coordinateRatio, QuotientGroup.lift_mk, MonoidHom.div_apply,
    div_self', MonoidHom.one_apply]

/-- Non-instance: on two points `Pℝ₊^X` is not trivial, `[(1, 2)] ≠ 1`.
Catalogue: qt-def-positive-reals-and-spaces-of-positive-functions. -/
theorem projFunctions_fin_two_ne_one : (QuotientGroup.mk f12 : ProjFunctions (Fin 2)) ≠ 1 := by
  intro h
  have := coordinateRatio_f12
  rw [h, map_one, Positive.val_one] at this
  norm_num at this

/-- One triangle whose sides `0` and `1` are matched. -/
abbrev foldGluing : TriangleGluing where
  Face := Unit
  pair := Equiv.swap ((), 0) ((), 1)
  pair_involutive := Equiv.swap_apply_self _ _

/-- Triangles `F` with no side matched. -/
abbrev openGluing (F : Type) [Fintype F] : TriangleGluing where
  Face := F
  pair := id
  pair_involutive _ := rfl

/-- Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
def puncturedTorusGluing : TriangleGluing where
  Face := Fin 2
  pair p := (Equiv.swap (0 : Fin 2) 1 p.1, p.2)
  pair_involutive p := by simp

/-- In the once-punctured torus every side is matched to a side of the other triangle: no side is
a boundary segment.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
theorem puncturedTorusGluing_pair_ne (p : Fin 2 × Fin 3) :
    puncturedTorusGluing.pair p ≠ p := by
  obtain ⟨f, i⟩ := p
  fin_cases f <;> simp [puncturedTorusGluing]

/-- Matching the sides `0`, `1` of one triangle makes them one edge (a self-folded triangle), and
the third side `2` a different edge.
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
theorem foldGluing_side :
    foldGluing.triangulation.side () 0 = foldGluing.triangulation.side () 1 ∧
      foldGluing.triangulation.side () 2 ≠ foldGluing.triangulation.side () 0 := by
  refine ⟨Quotient.sound (Or.inr (Equiv.swap_apply_left _ _).symm), fun h => ?_⟩
  have h' := Quotient.exact (s := foldGluing.sideSetoid) h
  change ((), (0 : Fin 3)) = ((), 2) ∨ ((), (0 : Fin 3)) = Equiv.swap ((), 0) ((), 1) ((), 2) at h'
  rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h'
  simp at h'

/-- With no side matched the gluing identifies nothing: the glued surface is the disjoint union of
the triangles (minus their vertices).
Catalogue: qt-con-triangulated-surface-as-a-gluing-of-triangles. -/
theorem openGluing_injective (F : Type) [Fintype F] :
    Function.Injective (openGluing F).idealRealization.toFun := by
  intro x y hxy
  have h := ((openGluing F).idealRealization.apply_eq_iff x y).1 hxy
  clear hxy
  induction h with
  | rel a b hab =>
    obtain ⟨f, g, i, j, t, hne, hs, -⟩ := hab
    have hs' : Quotient.mk (openGluing F).sideSetoid (f, i) = Quotient.mk _ (g, j) := hs
    exact absurd ((Quotient.exact hs').elim Eq.symm Eq.symm) hne
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Two triangles `0`, `1` with sides `s 0`, `s 1` and edges `Fin k`. -/
abbrev twoTriangles {k : ℕ} (s : Fin 2 → Fin 3 → Fin k)
    (h : ∀ e, Nat.card {p : Fin 2 × Fin 3 // s p.1 p.2 = e} ∈ [1, 2]) :
    CombinatorialTriangulation where
  Edge := Fin k
  Face := Fin 2
  side := s
  card_side := h

/-- Embedded square: faces `(0, 1, 2)`, `(0, 3, 4)`, flipped along `0`. -/
abbrev Δ₁ : CombinatorialTriangulation :=
  twoTriangles (k := 5) ![![0, 1, 2], ![0, 3, 4]] (by
    intro e; rw [Nat.card_eq_fintype_card]; revert e; decide)

/-- `λ_j = λ_k`: faces `(0, 1, 2)`, `(0, 3, 1)`. -/
abbrev Δ₃ : CombinatorialTriangulation :=
  twoTriangles (k := 4) ![![0, 1, 2], ![0, 3, 1]] (by
    intro e; rw [Nat.card_eq_fintype_card]; revert e; decide)

/-- `λ_l = λ_m`: faces `(0, 1, 2)`, `(0, 2, 3)` (case 3 rotated by `π`). -/
abbrev Δ₃r : CombinatorialTriangulation :=
  twoTriangles (k := 4) ![![0, 1, 2], ![0, 2, 3]] (by
    intro e; rw [Nat.card_eq_fintype_card]; revert e; decide)

/-- `λ_j = λ_k`, `λ_l = λ_m`: faces `(0, 1, 2)`, `(0, 2, 1)`, the thrice-punctured sphere. -/
abbrev Δ₅ : CombinatorialTriangulation :=
  twoTriangles (k := 3) ![![0, 1, 2], ![0, 2, 1]] (by
    intro e; rw [Nat.card_eq_fintype_card]; revert e; decide)

/-- Test, case 1: the embedded flip is case 1 and `σ(λ_i, λ_j) = -1 ≠ 0`, so `X_i X_j = q^{±2}
X_j X_i` (the sign is the convention of the Weil–Petersson form).
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
theorem Δ₁_case : Δ₁.diagonalExchangeCase (0 : Fin 2) (1 : Fin 2) 0 0 = .one ∧
    Δ₁.weilPetersson (Pi.single (0 : Fin 5) 1) (Pi.single (4 : Fin 5) 1) = -1 := by
  refine ⟨by decide, ?_⟩
  simp [CombinatorialTriangulation.weilPetersson, Fin.sum_univ_succ]

/-- Test, case 3: `λ_j = λ_k` is case 3 and `σ(λ_i, λ_j) = 0`, so `X_i X_j = X_j X_i`.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
theorem Δ₃_case : Δ₃.diagonalExchangeCase (0 : Fin 2) (1 : Fin 2) 0 0 = .three ∧
    Δ₃.weilPetersson (Pi.single (0 : Fin 4) 1) (Pi.single (1 : Fin 4) 1) = 0 := by
  refine ⟨by decide, ?_⟩
  simp [CombinatorialTriangulation.weilPetersson, Fin.sum_univ_succ]

/-- Up to the rotation by `π`: `λ_l = λ_m` is also case 3, and `σ(λ_i, λ_l) = 0`.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
theorem Δ₃r_case : Δ₃r.diagonalExchangeCase (0 : Fin 2) (1 : Fin 2) 0 0 = .three ∧
    Δ₃r.weilPetersson (Pi.single (0 : Fin 4) 1) (Pi.single (2 : Fin 4) 1) = 0 := by
  refine ⟨by decide, ?_⟩
  simp [CombinatorialTriangulation.weilPetersson, Fin.sum_univ_succ]

/-- Test, case 5: the thrice-punctured sphere is case 5 and `σ(λ_i, λ_j) = 0`.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
theorem Δ₅_case : Δ₅.diagonalExchangeCase (0 : Fin 2) (1 : Fin 2) 0 0 = .five ∧
    Δ₅.weilPetersson (Pi.single (0 : Fin 3) 1) (Pi.single (1 : Fin 3) 1) = 0 := by
  refine ⟨by decide, ?_⟩
  simp [CombinatorialTriangulation.weilPetersson, Fin.sum_univ_succ]

/-- `λ_j = λ_m`, `g` self-folded: faces `(0, 1, 2)`, `(0, 3, 3)`. -/
abbrev Δ₃' : CombinatorialTriangulation :=
  twoTriangles (k := 4) ![![0, 1, 2], ![0, 3, 3]] (by
    intro e; rw [Nat.card_eq_fintype_card]; revert e; decide)

/-- `λ_j = λ_m`, `λ_k = λ_l`, both faces self-folded: faces `(0, 1, 1)`, `(0, 2, 2)`. -/
abbrev Δ₅' : CombinatorialTriangulation :=
  twoTriangles (k := 3) ![![0, 1, 1], ![0, 2, 2]] (by
    intro e; rw [Nat.card_eq_fintype_card]; revert e; decide)

/-- Test, case 3': `λ_j = λ_m` (a self-folded face) is case 3' and `σ(λ_i, λ_j) = 0`, so
`X_i X_j = X_j X_i`.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
theorem Δ₃'_case : Δ₃'.diagonalExchangeCase (0 : Fin 2) (1 : Fin 2) 0 0 = .three' ∧
    Δ₃'.weilPetersson (Pi.single (0 : Fin 4) 1) (Pi.single (3 : Fin 4) 1) = 0 := by
  refine ⟨by decide, ?_⟩
  simp [CombinatorialTriangulation.weilPetersson, Fin.sum_univ_succ]

/-- Test, case 5': both faces self-folded is case 5' and `σ(λ_i, λ_j) = 0`.
Catalogue: qt-def-classification-of-diagonal-exchange-configurations-cases-1-5. -/
theorem Δ₅'_case : Δ₅'.diagonalExchangeCase (0 : Fin 2) (1 : Fin 2) 0 0 = .five' ∧
    Δ₅'.weilPetersson (Pi.single (0 : Fin 3) 1) (Pi.single (2 : Fin 3) 1) = 0 := by
  refine ⟨by decide, ?_⟩
  simp [CombinatorialTriangulation.weilPetersson, Fin.sum_univ_succ]

section Positivity
variable (π C : Type*) [Group π] [MulAction π C]

/-- The Weyl element `!![0, -1; 1, 0]`. -/
def W : SpecialLinearGroup (Fin 2) ℝ := ⟨!![0, -1; 1, 0], by simp [det_fin_two]⟩

theorem weyl_eq : ((((longestWord 1).map simpleReflectionLift).prod :
    SpecialLinearGroup (Fin (1 + 1)) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, -1; 1, 0] := by
  have hw : longestWord 1 = [0] := by decide
  simp only [hw, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  show Matrix.transvection (1 : Fin 2) 0 (1 : ℝ) * Matrix.transvection 0 1 (-1) *
    Matrix.transvection 1 0 1 = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply, Fin.sum_univ_two, Matrix.transvection, single_apply, one_apply]

theorem minus_eq : flagMinus 1 ℝ = QuotientGroup.mk W := by
  unfold flagMinus
  congr 1
  ext i j
  rw [weyl_eq]
  rfl

theorem flagPlus_ne_flagMinus : flagPlus 1 ℝ ≠ flagMinus 1 ℝ := by
  rw [minus_eq, flagPlus, Ne, QuotientGroup.eq, inv_one, one_mul]
  intro h
  have h10 : (W : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0 := h (show id (0 : Fin 2) < id 1 by decide)
  simp [W] at h10

/-- The trivial representation with the constant framing `B⁺`. -/
def constPair : EquivariantPair π (ProjGenLinGroup (Fin 2) ℝ) C (FlagVariety 1 ℝ) :=
  ⟨(1, fun _ => flagPlus 1 ℝ), fun γ c => by simp⟩

/-- Degenerate case: with no quadrilateral (no internal edge) every class is positive.
Catalogue: qt-def-positive-element-of-x-g-r-g-r-relative-to-a-triangulation. -/
theorem positiveFramedClasses_of_isEmpty (n : ℕ) {Q : Type*} [IsEmpty Q]
    (quad : Q → Fin 4 → C) : positiveFramedClasses n π C quad = Set.univ :=
  Set.eq_univ_of_forall fun x => Quotient.inductionOn' x fun p => ⟨p, rfl, isEmptyElim⟩

/-- Non-instance: a constant framing (all flags `B⁺`) is not positive as soon as `T` has a
quadrilateral (`B⁺` is not opposite itself).
Catalogue: qt-def-positive-element-of-x-g-r-g-r-relative-to-a-triangulation. -/
theorem constPair_not_mem {Q : Type*} [Nonempty Q] (quad : Q → Fin 4 → C) :
    Quotient.mk'' (constPair π C) ∉ positiveFramedClasses 1 π C quad := by
  rintro ⟨p, hp, hpos⟩
  obtain ⟨g, rfl⟩ := Quotient.exact hp
  obtain ⟨h, u, -, hu⟩ := hpos (Classical.arbitrary Q)
  obtain ⟨a, ha⟩ := Quotient.exact hu
  have key : positiveFlagTuple 1 u (0 : Fin 4) = positiveFlagTuple 1 u (1 : Fin 4) := by
    rw [← congrFun ha 0, ← congrFun ha 1]; rfl
  simp [positiveFlagTuple] at key
  exact flagPlus_ne_flagMinus key

/-- The trivial representation of the trivial subgroup of `Perm (Fin 4)` with the positive
framing `i ↦ positiveFlagTuple 1 (fun _ => unitri 1) i` on `Fin 4`. -/
def posPair : EquivariantPair (⊥ : Subgroup (Equiv.Perm (Fin 4)))
    (ProjGenLinGroup (Fin 2) ℝ) (Fin 4) (FlagVariety 1 ℝ) :=
  ⟨(1, positiveFlagTuple 1 (fun _ => TotalPositivitySanity.unitri 1)), fun γ c => by
    obtain ⟨γ, hγ⟩ := γ
    rw [Subgroup.mem_bot] at hγ
    subst hγ
    simp⟩

/-- Instance: one quadrilateral `quad = id` on `Fin 4`, trivial `π`; the class of the trivial
representation with the framing `positiveFlagTuple 1 (fun _ => unitri 1)` is positive (take
`h = 1`).
Catalogue: qt-def-positive-element-of-x-g-r-g-r-relative-to-a-triangulation. -/
theorem posPair_mem : Quotient.mk'' posPair ∈
    positiveFramedClasses 1 (⊥ : Subgroup (Equiv.Perm (Fin 4))) (Fin 4) (fun _ : Unit => id) :=
  ⟨posPair, rfl, fun _ => ⟨1, fun _ => TotalPositivitySanity.unitri 1,
    fun _ => TotalPositivitySanity.unitri_mem_positive, by
    show configurationSpace.mk _ = configurationSpace.mk _
    congr 1; funext v
    exact (one_smul (ProjGenLinGroup (Fin 2) ℝ) _).symm⟩⟩

end Positivity

end PositiveTriangulationSanity

end
