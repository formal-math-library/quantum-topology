/-
Tests for the lattice of the differences of integral charges.
-/
import Canon.Lemmas.ThreeDIndex.EdgeLift
import Canon.Published2.ChargeLattice
import Canon.Published2.FacePairing
import Canon.Published2.GluingFlag.Basic
import Canon.Published2.GluingOrientation
import Canon.Published2.NeumannForm.Sanity
import Canon.QuantumHyperbolic.DTriangulation

/-!
# Tests for the lattice of integral charges

The changes are computed from Neumann's symplectic form, and in an oriented triangulation they carry
integral charges to integral charges.
-/

namespace Published2.ChargeLattice.Sanity

open TuraevViro TuraevViro.GluedTetrahedra Finset Equiv

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

private theorem filter_parameterIndex : ∀ π : Perm (Fin 4),
    ({y | y.parameterIndex = (leadingEdge π).parameterIndex + (if Perm.sign π = 1 then 1 else 2)} :
        Finset TetEdge) = {TetEdge.join (π 0) (π 2), TetEdge.join (π 1) (π 3)} ∧
      ({y | y.parameterIndex = (leadingEdge π).parameterIndex +
        (if Perm.sign π = 1 then 2 else 1)} : Finset TetEdge) =
          {TetEdge.join (π 0) (π 3), TetEdge.join (π 1) (π 2)} ∧
      TetEdge.join (π 0) (π 2) ≠ TetEdge.join (π 1) (π 3) ∧
      TetEdge.join (π 0) (π 3) ≠ TetEdge.join (π 1) (π 2) := by
  decide +kernel

/-- Value. If `a`, `b`, `c`, `d` are the vertices of a tetrahedron in a positive order, the change
of the charge of the edge `ab` is the sum of the integers on `ac` and `bd` minus the sum of those on
`ad` and `bc`. -/
theorem chargeChange_leadingEdge (s : T.Tet → ℤˣ) (l : T.Edge → ℤ) (t : T.Tet)
    (π : Perm (Fin 4)) :
    chargeChange T s l t (leadingEdge π) = s t * Perm.sign π *
      (l (T.joinEdge t (π 0) (π 2)) + l (T.joinEdge t (π 1) (π 3)) -
        (l (T.joinEdge t (π 0) (π 3)) + l (T.joinEdge t (π 1) (π 2)))) := by
  obtain ⟨h1, h2, h3, h4⟩ := filter_parameterIndex π
  rcases Int.units_eq_one_or (Perm.sign π) with h | h
  · rw [if_pos h] at h1 h2
    rw [chargeChange, h1, h2, sum_pair h3, sum_pair h4, h, Units.val_one, mul_one]
    rfl
  · rw [if_neg (by rw [h]; decide)] at h1 h2
    rw [chargeChange, h1, h2, sum_pair h3, sum_pair h4, h, Units.val_neg, Units.val_one]
    simp only [joinEdge]
    ring

/-- Example. An edge that is the edge `02` of the positive tetrahedron `t` and no other edge of it,
as the central edge after a move that replaces two tetrahedra by three, adds `1` to the charge of
`01` and subtracts `1` from the charge of `12`. -/
theorem chargeChange_single [DecidableEq T.Edge] {s : T.Tet → ℤˣ} {t : T.Tet} {e : T.Edge}
    (hs : s t = 1) (he : ∀ y, T.edge t y = e ↔ y = TetEdge.join 0 2) :
    chargeChange T s (Pi.single e 1) t (TetEdge.join 0 1) = 1 ∧
      chargeChange T s (Pi.single e 1) t (TetEdge.join 1 2) = -1 ∧
      chargeChange T s (Pi.single e 1) t (TetEdge.join 0 2) = 0 := by
  simp only [chargeChange, hs, Units.val_one, one_mul, Pi.single_apply, he]
  decide +kernel

/-- Link. The change at an edge `x` is the value of Neumann's symplectic form for the edge `x` and
the combination of the edges of the tetrahedron with the given coefficients. -/
theorem chargeChange_eq_tetrahedronForm (s : T.Tet → ℤˣ) (l : T.Edge → ℤ) (t : T.Tet)
    (x : TetEdge) : chargeChange T s l t x =
      s t * NeumannForm.tetrahedronForm (Submodule.Quotient.mk (Pi.single x.parameterIndex 1))
        (Submodule.Quotient.mk fun j => ∑ y with y.parameterIndex = j, l (T.edge t y)) := by
  rw [NeumannForm.Sanity.tetrahedronForm_mk, chargeChange]
  generalize x.parameterIndex = j
  fin_cases j <;> simp <;> ring

/-- Every edge of a tetrahedron is the first edge of four orderings. -/
private theorem card_filter_leadingEdge : ∀ x : TetEdge,
    #{π : Perm (Fin 4) | leadingEdge π = x} = 4 := by
  decide +kernel

private theorem sum_leadingEdge (g : TetEdge → ℤ) :
    ∑ π : Perm (Fin 4), g (leadingEdge π) = 4 * ∑ x, g x := by
  rw [← sum_fiberwise univ leadingEdge, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_congr rfl fun π hπ => congrArg g (mem_filter.1 hπ).2, sum_const,
    card_filter_leadingEdge, nsmul_eq_mul, Nat.cast_ofNat]

private theorem edge_leadingEdge (t : T.Tet) (π : Perm (Fin 4)) :
    T.edge t (leadingEdge π) = T.joinEdge t (π 0) (π 1) :=
  congrArg (T.edge t) (Subtype.ext (by simp [leadingEdge, TetEdge.join, TetEdge.mk']))

open Classical GluingFlag in
/-- Property. The changes around an edge of an oriented triangulation have the sum zero. -/
theorem sum_chargeChange {s : T.Tet → ℤˣ}
    (hs : GluingOrientation.IsOrientation (FacePairing.facePairing T) s) (l : T.Edge → ℤ)
    (e : T.Edge) :
    ∑ x : T.Tet × TetEdge with T.edge x.1 x.2 = e, chargeChange T s l x.1 x.2 = 0 := by
  let φ : Flag T.Tet → ℤ := fun F => if T.joinEdge F.1 (F.2 0) (F.2 1) = e then
    s F.1 * Perm.sign F.2 * (l (T.joinEdge F.1 (F.2 0) (F.2 2)) -
      l (T.joinEdge F.1 (F.2 1) (F.2 2))) else 0
  have h0 : ∑ F, φ F = 0 := by
    have h1 : ∀ F, φ (adjacent (FacePairing.facePairing T) 3 F) = -φ F := by
      rintro ⟨t, π⟩
      have hs' : s (T.neighbourSide t (π 3)).1 = -(Perm.sign (T.gluingPerm t (π 3)) * s t) :=
        hs (t, π 3)
      have he : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → j ≠ 3 → T.joinEdge (T.neighbourSide t (π 3)).1
          ((T.gluingPerm t (π 3) * π) i) ((T.gluingPerm t (π 3) * π) j) =
            T.joinEdge t (π i) (π j) := fun i j hij hi hj =>
        T.joinEdge_neighbourSide (π.injective.ne hij) (π.injective.ne hi) (π.injective.ne hj)
      change φ ((T.neighbourSide t (π 3)).1, T.gluingPerm t (π 3) * π) = _
      simp only [φ]
      rw [he 0 1 (by decide) (by decide) (by decide), he 0 2 (by decide) (by decide) (by decide),
        he 1 2 (by decide) (by decide) (by decide), hs', Perm.sign_mul]
      split_ifs
      · have : ((Perm.sign (T.gluingPerm t (π 3)) : ℤˣ) : ℤ) *
            (Perm.sign (T.gluingPerm t (π 3)) : ℤˣ) = 1 := by
          rw [← Units.val_mul, Int.units_mul_self, Units.val_one]
        push_cast
        linear_combination -(s t * Perm.sign π * (l (T.joinEdge t (π 0) (π 2)) -
          l (T.joinEdge t (π 1) (π 2))) : ℤ) * this
      · simp
    have h2 := Equiv.sum_comp (adjacent (FacePairing.facePairing T) 3) φ
    simp only [h1, sum_neg_distrib] at h2
    omega
  have h1 : ∀ t π, (if T.edge t (leadingEdge π) = e then chargeChange T s l t (leadingEdge π)
      else 0) = φ (t, π) + φ (t, π * swap 2 3) := by
    intro t π
    simp only [φ, edge_leadingEdge, chargeChange_leadingEdge, Perm.mul_apply, Perm.sign_mul,
      Perm.sign_swap (show (2 : Fin 4) ≠ 3 by decide), swap_apply_left,
      show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide]
    split_ifs
    · push_cast
      ring
    · simp
  have h2 : 4 * ∑ x : T.Tet × TetEdge with T.edge x.1 x.2 = e, chargeChange T s l x.1 x.2 = 0 := by
    rw [sum_filter, Fintype.sum_prod_type, mul_sum]
    have h3 : ∀ t, ∑ π : Perm (Fin 4), φ (t, π * swap 2 3) = ∑ π, φ (t, π) := fun t =>
      Equiv.sum_comp (Equiv.mulRight (swap 2 3)) fun π => φ (t, π)
    refine (sum_congr rfl fun t _ => (sum_leadingEdge fun x =>
      if T.edge t x = e then chargeChange T s l t x else 0).symm).trans ?_
    simp only [h1, sum_add_distrib, h3, ← Fintype.sum_prod_type, h0, add_zero]
  omega

/-- The sum of the integers on the three edges of a side of a tetrahedron. -/
private def sideSum (l : T.Edge → ℤ) (y : T.Tet × Fin 4) : ℤ :=
  ∑ x : TetEdge with y.2 ∉ x.1, l (T.edge y.1 x)

private theorem filter_notMem : ∀ π : Perm (Fin 4), ({x | π 3 ∉ x.1} : Finset TetEdge) =
    {TetEdge.join (π 0) (π 1), TetEdge.join (π 0) (π 2), TetEdge.join (π 1) (π 2)} ∧
    TetEdge.join (π 0) (π 1) ∉ ({TetEdge.join (π 0) (π 2), TetEdge.join (π 1) (π 2)} :
      Finset TetEdge) ∧ TetEdge.join (π 0) (π 2) ≠ TetEdge.join (π 1) (π 2) := by
  decide +kernel

private theorem sideSum_eq (l : T.Edge → ℤ) (t : T.Tet) (π : Perm (Fin 4)) :
    sideSum l (t, π 3) = l (T.joinEdge t (π 0) (π 1)) + (l (T.joinEdge t (π 0) (π 2)) +
      l (T.joinEdge t (π 1) (π 2))) := by
  obtain ⟨h1, h2, h3⟩ := filter_notMem π
  rw [sideSum, h1, sum_insert h2, sum_pair h3]
  rfl

private theorem sideSum_neighbourSide (l : T.Edge → ℤ) (t : T.Tet) (a : Fin 4) :
    sideSum l (T.neighbourSide t a) = sideSum l (t, a) := by
  obtain ⟨π, rfl⟩ : ∃ π : Perm (Fin 4), π 3 = a := ⟨swap 3 a, swap_apply_left 3 a⟩
  have he : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → j ≠ 3 → T.joinEdge (T.neighbourSide t (π 3)).1
      ((T.gluingPerm t (π 3) * π) i) ((T.gluingPerm t (π 3) * π) j) =
        T.joinEdge t (π i) (π j) := fun i j hij hi hj =>
    T.joinEdge_neighbourSide (π.injective.ne hij) (π.injective.ne hi) (π.injective.ne hj)
  have h := sideSum_eq l (T.neighbourSide t (π 3)).1 (T.gluingPerm t (π 3) * π)
  rw [he 0 1 (by decide) (by decide) (by decide), he 0 2 (by decide) (by decide) (by decide),
    he 1 2 (by decide) (by decide) (by decide), ← sideSum_eq, Perm.mul_apply,
    T.gluingPerm_apply_self] at h
  exact h

private theorem exists_ordering : ∀ (x : TetEdge) (a b : Fin 4), a ≠ b → a ∉ x.1 → b ∉ x.1 →
    ∃ π : Perm (Fin 4), leadingEdge π = x ∧ π 2 = a ∧ π 3 = b := by
  decide +kernel

private theorem even_chargeChange_add (s : T.Tet → ℤˣ) (l : T.Edge → ℤ) (t : T.Tet) {x : TetEdge}
    {a b : Fin 4} (hab : a ≠ b) (ha : a ∉ x.1) (hb : b ∉ x.1) :
    Even (chargeChange T s l t x + (sideSum l (t, a) + sideSum l (t, b))) := by
  obtain ⟨π, rfl, rfl, rfl⟩ := exists_ordering x a b hab ha hb
  have h := sideSum_eq l t (π * swap 2 3)
  simp only [Perm.mul_apply, swap_apply_left, swap_apply_right,
    show swap (2 : Fin 4) 3 0 = 0 by decide, show swap (2 : Fin 4) 3 1 = 1 by decide] at h
  rw [chargeChange_leadingEdge, sideSum_eq, h, ← Units.val_mul]
  rcases Int.units_eq_one_or (s t * Perm.sign π) with h | h <;> rw [h]
  · exact ⟨l (T.joinEdge t (π 0) (π 1)) + l (T.joinEdge t (π 0) (π 2)) +
      l (T.joinEdge t (π 1) (π 3)), by simp only [Units.val_one]; ring⟩
  · exact ⟨l (T.joinEdge t (π 0) (π 1)) + l (T.joinEdge t (π 0) (π 3)) +
      l (T.joinEdge t (π 1) (π 2)), by simp only [Units.val_neg, Units.val_one]; ring⟩

/-- Property. The changes at the three edges that meet in a vertex of a tetrahedron have the sum
zero. -/
theorem sum_chargeChange_corner (s : T.Tet → ℤˣ) (l : T.Edge → ℤ) (t : T.Tet) (a : Fin 4) :
    ∑ x : TetEdge with a ∈ x.1, chargeChange T s l t x = 0 := by
  have h : ∀ a : Fin 4, ({x : TetEdge | a ∈ x.1} : Finset TetEdge).image TetEdge.parameterIndex =
        univ ∧ ∀ x : TetEdge, a ∈ x.1 → ∀ y : TetEdge, a ∈ y.1 →
          x.parameterIndex = y.parameterIndex → x = y := by
    decide +kernel
  have h' := sum_image (f := fun j => s t * (∑ y with TetEdge.parameterIndex y = j + 1,
      l (T.edge t y) - ∑ y with TetEdge.parameterIndex y = j + 2, l (T.edge t y)))
    (s := ({x : TetEdge | a ∈ x.1} : Finset TetEdge)) (g := TetEdge.parameterIndex)
    fun x hx y hy => (h a).2 x (by simpa using hx) y (by simpa using hy)
  refine h'.symm.trans ?_
  rw [(h a).1, Fin.sum_univ_three]
  simp only [zero_add, show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

open Classical in
/-- Property. In an oriented triangulation the changes carry integral charges to integral
charges. -/
theorem isIntegralCharge_add {s : T.Tet → ℤˣ}
    (hs : GluingOrientation.IsOrientation (FacePairing.facePairing T) s) {H : Set T.Edge}
    {c : T.Tet → TetEdge → ℤ} (hc : QuantumHyperbolic.IsIntegralCharge T H c) (l : T.Edge → ℤ) :
    QuantumHyperbolic.IsIntegralCharge T H fun t x => c t x + chargeChange T s l t x := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  refine ⟨fun t x y hxy => ?_, fun t a => ?_, fun e => ?_, fun m _ tet enter leave x hx hx' => ?_⟩
  · have h : ∀ x y : TetEdge, Disjoint x.1 y.1 → x.parameterIndex = y.parameterIndex := by
      decide +kernel
    exact congrArg₂ (· + ·) (h1 t x y hxy) (by rw [chargeChange, chargeChange, h x y hxy])
  · rw [sum_add_distrib, h2, add_eq_left]
    exact sum_chargeChange_corner s l t a
  · rw [sum_add_distrib, h3, sum_chargeChange hs, add_zero]
  · rw [sum_add_distrib]
    refine (h4 m tet enter leave x hx hx').add ?_
    have h5 : ∀ i, sideSum l (tet i, leave i) = sideSum l (tet (i + 1), enter (i + 1)) := by
      intro i
      obtain ⟨-, f, b, h, h'⟩ := hx i
      rw [← sideSum_neighbourSide, neighbourSide, ← h, T.side.symm_apply_apply, h']
    have h6 : Even (∑ i, (chargeChange T s l (tet i) (x i) +
        (sideSum l (tet i, enter i) + sideSum l (tet i, leave i)))) :=
      even_sum _ fun i _ => even_chargeChange_add s l (tet i) (hx i).1 (hx' i).1 (hx' i).2
    have h7 : ∑ i, sideSum l (tet i, leave i) = ∑ i, sideSum l (tet i, enter i) :=
      (sum_congr rfl fun i _ => h5 i).trans
        (Equiv.sum_comp (Equiv.addRight (1 : Fin m)) fun i => sideSum l (tet i, enter i))
    rw [sum_add_distrib, sum_add_distrib, h7] at h6
    exact (Int.even_add.1 h6).2 ⟨_, rfl⟩

end Published2.ChargeLattice.Sanity
