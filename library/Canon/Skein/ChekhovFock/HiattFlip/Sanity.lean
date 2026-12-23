import Canon.Skein.ChekhovFock.HiattFlip
import Canon.Lemmas.Skein.HiattFlip
import Canon.Lemmas.QuantumTorus.DilogRatioProduct

/-!
# Tests for Hiatt's coordinate change for a diagonal exchange

`Skein.ChekhovFock.IsHiattFlip` is tested for an arbitrary labelling and on the square of
Figure 25 of Bonahon and Wong, whose labels are also those of their description of Hiatt's
isomorphism. The factors `F s (x)` of its values are computed for `s = 0, 1, 2, -1, -2`, satisfy
the recursion `F (s + 1) (x) = F s (x) (1 + q ^ (2 s + 1) x)`, which determines them, and are the
powers `(1 + x) ^ s` at `q = 1`. When the diagonal is shared by two different faces and is a side
at these two places only, there is exactly one isomorphism with the required values. On the
square, in the labels of the figure, the values are computed on the squares of the generators,
where they are the formulas of Chekhov and Fock for an embedded diagonal exchange, on four of
the blocks of balanced monomials listed by Bonahon and Wong, two of which show how the
denominators of the coordinate change cancel, and on the four blocks that the corners of the
square contribute to the central elements of the vertices. The coordinate changes of two
successive exchanges of the same diagonal compose to the identification of the monomials, the
Reflexivity Relation of Hiatt. Finally, for any square with four distinct sides, the values on
the normal form of the balanced monomials are those by which Bonahon and Wong describe Hiatt's
isomorphism.
-/

namespace Skein.HiattFlipSanity

open QuantumTorus

/-- The square of Figure 25 of Bonahon and Wong, cut along its diagonal `1` from the upper right
to the lower left corner: the face `0` has the sides `1`, `2` (top), `5` (left) and the face `1`
the sides `1`, `4` (bottom), `3` (right), both read counterclockwise. The label `0` is not
used. -/
def fig : Fin 2 → Fin 3 → Fin 6 := ![![1, 2, 5], ![1, 4, 3]]

/-! ### The factors of the coordinate change -/

section Factor

variable {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D]

/-- The factor `F s (x)` is the finite quantum dilogarithm ratio of the lemma library, which is
defined by recursion on the number of factors. -/
theorem flipFactor_eq_dilogRatio (q : Kˣ) (x : D) (s : ℤ) :
    ChekhovFock.flipFactor q x s = dilogRatio q x s :=
  (dilogRatio_eq_prod q x s).symm

/-- `F 0 (x) = 1`. -/
theorem flipFactor_zero (q : Kˣ) (x : D) : ChekhovFock.flipFactor q x 0 = 1 := by
  rw [flipFactor_eq_dilogRatio, dilogRatio_zero]

/-- `F 1 (x) = 1 + q x`. -/
theorem flipFactor_one (q : Kˣ) (x : D) : ChekhovFock.flipFactor q x 1 = 1 + (q : K) • x := by
  rw [flipFactor_eq_dilogRatio, dilogRatio_one]

/-- `F 2 (x) = (1 + q x) (1 + q ^ 3 x)`. -/
theorem flipFactor_two (q : Kˣ) (x : D) :
    ChekhovFock.flipFactor q x 2 = (1 + (q : K) • x) * (1 + ((q ^ 3 : Kˣ) : K) • x) := by
  rw [flipFactor_eq_dilogRatio, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, dilogRatio_natCast,
    dilogPoly_succ, dilogPoly_one, dilogFactor]
  norm_num

/-- `F (-1) (x)` is the inverse of `1 + q⁻¹ x`. -/
theorem flipFactor_neg_one (q : Kˣ) (x : D) :
    ChekhovFock.flipFactor q x (-1) = (1 + ((q⁻¹ : Kˣ) : K) • x)⁻¹ := by
  rw [flipFactor_eq_dilogRatio, dilogRatio_neg_one]

/-- `F (-2) (x)` is the inverse of `(1 + q⁻¹ x) (1 + q⁻³ x)`. -/
theorem flipFactor_neg_two (q : Kˣ) (x : D) :
    ChekhovFock.flipFactor q x (-2) =
      ((1 + ((q⁻¹ : Kˣ) : K) • x) * (1 + (((q ^ 3)⁻¹ : Kˣ) : K) • x))⁻¹ := by
  unfold ChekhovFock.flipFactor
  rw [if_neg (by decide), show (-(-2 : ℤ)).toNat = 2 from rfl]
  simp [List.range_succ, zpow_neg]

/-- The recursion: when none of the factors `1 + q ^ (2 a + 1) x` vanishes,
`F (s + 1) (x) = F s (x) (1 + q ^ (2 s + 1) x)` for every integer `s`. With `F 0 (x) = 1` this
determines the factors for all `s`, positive and negative. -/
theorem flipFactor_add_one {q : Kˣ} {x : D}
    (hx : ∀ a : ℤ, 1 + ((q ^ (2 * a + 1) : Kˣ) : K) • x ≠ 0) (s : ℤ) :
    ChekhovFock.flipFactor q x (s + 1) =
      ChekhovFock.flipFactor q x s * (1 + ((q ^ (2 * s + 1) : Kˣ) : K) • x) := by
  rw [flipFactor_eq_dilogRatio, flipFactor_eq_dilogRatio]
  exact dilogRatio_add_one hx s

/-- At `q = 1` the factor `F s (x)` is the power `(1 + x) ^ s`, the factor of the change of the
shear coordinates under a diagonal exchange. -/
theorem flipFactor_one_left (x : D) (s : ℤ) :
    ChekhovFock.flipFactor (1 : Kˣ) x s = (1 + x) ^ s := by
  unfold ChekhovFock.flipFactor
  split_ifs with h
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
    simp
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, s = -(n : ℤ) := ⟨(-s).toNat, by omega⟩
    simp

end Factor

/-! ### Existence and uniqueness -/

/-- When the diagonal is shared by two different faces and is a side at these two places only,
and there are finitely many edges, the isomorphism built from the mutation of quantum tori is
Hiatt's coordinate change for the diagonal exchange. -/
theorem isHiattFlip_hiattFlipEquiv {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    [Finite E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) :
    ChekhovFock.IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      (ChekhovFock.hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi) :=
  ⟨hf, h₁₂, rfl, fun k hk x hx => by
    rw [flipFactor_eq_dilogRatio]
    exact ChekhovFock.coe_hiattFlipEquiv_monomial ω side f₁ k₁ f₂ k₂ hf h₁₂ hi k hk x hx⟩

/-- For finitely many edges, two isomorphisms that are Hiatt's coordinate change for the same
diagonal exchange are equal. -/
theorem eq_of_isHiattFlip {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] [Finite E]
    {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ θ' : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side)
    (h : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    (h' : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ') : θ = θ' := by
  have key : (θ : ChekhovFock.balancedFraction ω side' →ₐ[R]
      ChekhovFock.balancedFraction ω side) = θ' :=
    ChekhovFock.algHom_ext_balancedFraction ω side' fun k hk x hx =>
      Subtype.ext ((h.2.2.2 k hk x hx).trans (h'.2.2.2 k hk x hx).symm)
  exact AlgEquiv.ext fun x => DFunLike.congr_fun key x

/-- When the diagonal is shared by two different faces and is a side at these two places only,
and there are finitely many edges, there is exactly one isomorphism that is Hiatt's coordinate
change for the diagonal exchange. -/
theorem existsUnique_isHiattFlip {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    [Finite E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂)) :
    ∃! θ : ChekhovFock.balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R]
        ChekhovFock.balancedFraction ω side,
      ChekhovFock.IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ θ :=
  ⟨ChekhovFock.hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi,
    isHiattFlip_hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi,
    fun θ hθ => eq_of_isHiattFlip ω side _ f₁ k₁ f₂ k₂ θ _ hθ
      (isHiattFlip_hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi)⟩

/-- Hiatt's coordinate change is only defined between a labelling and its diagonal exchange at
an edge shared by two different faces. -/
theorem side_eq_of_isHiattFlip {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side)
    (h : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) :
    f₁ ≠ f₂ ∧ side f₁ k₁ = side f₂ k₂ ∧ side' = Surface.flipSide side f₁ k₁ f₂ k₂ :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- The values of Hiatt's coordinate change on the balanced monomials, with the factor written
as the finite quantum dilogarithm ratio of the lemma library. -/
theorem apply_eq_of_isHiattFlip {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    {R : Type*} [CommRing R] [IsDomain R] {ω : Rˣ} {side side' : F → Fin 3 → E} {f₁ : F}
    {k₁ : Fin 3} {f₂ : F} {k₂ : Fin 3}
    {θ : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side}
    (h : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ) (k : E → ℤ)
    (hk : k ∈ Surface.balancedExponents side') (x : ChekhovFock.balancedFraction ω side')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      toFractionField ω (Surface.edgeForm side') (ChekhovFock.monomial ω side' k)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      dilogRatio (ω ^ 4)
          (toFractionField ω (Surface.edgeForm side)
            (ChekhovFock.monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
          ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
            k (side f₂ (k₂ + 2))) / 2) *
        toFractionField ω (Surface.edgeForm side)
          (ChekhovFock.monomial ω side (Function.update k (side f₁ k₁)
            (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁)))) := by
  rw [← flipFactor_eq_dilogRatio]
  exact h.2.2.2 k hk x hx

/-! ### Values on the square of Figure 25 -/

/-- The image in the skew field of fractions of the Weyl ordered monomial with exponent `k`. -/
noncomputable def mono {F E : Type*} [Fintype F] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (side : F → Fin 3 → E) (k : E → ℤ) : QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  toFractionField ω (Surface.edgeForm side) (ChekhovFock.monomial ω side k)

/-- The labelling after the diagonal exchange in the square of Figure 25: the new faces have the
sides `1, 5, 4` and `1, 3, 2`. -/
theorem flipSide_fig : Surface.flipSide fig 0 0 1 0 = ![![1, 5, 4], ![1, 3, 2]] := by
  decide

/-- The values of Hiatt's coordinate change on the square of Figure 25, in the labels of the
figure: the monomial with a balanced exponent `k` of the new triangulation goes to the
factor `F s` with index `s = (k 2 - k 5 + k 4 - k 3) / 2` in the square of the generator of the
old diagonal, times the monomial whose exponent is `k` away from the diagonal and
`k 5 + k 3 - k 1` at the diagonal. -/
theorem fig_value {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (θ : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0) ≃ₐ[R]
      ChekhovFock.balancedFraction ω fig)
    (h : ChekhovFock.IsHiattFlip ω fig (Surface.flipSide fig 0 0 1 0) 0 0 1 0 θ) (k : Fin 6 → ℤ)
    (hk : Even (k 1 + k 5 + k 4) ∧ Even (k 1 + k 3 + k 2))
    (x : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0))
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) k) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      ChekhovFock.flipFactor (ω ^ 4) (mono ω fig (2 • Pi.single 1 1))
          ((k 2 - k 5 + k 4 - k 3) / 2) *
        mono ω fig (Function.update k 1 (k 5 + k 3 - k 1)) := by
  refine h.2.2.2 k ?_ x hx
  intro f
  fin_cases f
  · exact hk.1
  · exact hk.2


/-- The same values with the index of the factor and the new exponent computed. -/
theorem fig_value_of_eq {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (θ : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0) ≃ₐ[R]
      ChekhovFock.balancedFraction ω fig)
    (h : ChekhovFock.IsHiattFlip ω fig (Surface.flipSide fig 0 0 1 0) 0 0 1 0 θ) (k : Fin 6 → ℤ)
    (hk : Even (k 1 + k 5 + k 4) ∧ Even (k 1 + k 3 + k 2))
    (x : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0))
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) k) (s : ℤ) (k' : Fin 6 → ℤ)
    (hs : (k 2 - k 5 + k 4 - k 3) / 2 = s) (hk' : Function.update k 1 (k 5 + k 3 - k 1) = k') :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      ChekhovFock.flipFactor (ω ^ 4) (mono ω fig (2 • Pi.single 1 1)) s * mono ω fig k' := by
  rw [fig_value ω θ h k hk x hx, hs, hk']

section Values

variable {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
  (θ : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0) ≃ₐ[R]
    ChekhovFock.balancedFraction ω fig)
  (h : ChekhovFock.IsHiattFlip ω fig (Surface.flipSide fig 0 0 1 0) 0 0 1 0 θ)
  (x : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0))

include h

/-- The formula of Chekhov and Fock for the diagonal: the square `X' 1` of the generator of the
new diagonal goes to the inverse of the square `X 1` of the generator of the old diagonal. -/
theorem fig_diag
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 1 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      (mono ω fig (2 • Pi.single 1 1))⁻¹ := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (-(2 • Pi.single 1 1)) (by decide) (by decide),
    flipFactor_zero, one_mul]
  exact (ChekhovFock.inv_toFractionField_monomial ω fig _).symm

/-- The formula of Chekhov and Fock for the top side: `X' 2` goes to `(1 + q X 1) X 2`, with
`q = ω ^ 4`. -/
theorem fig_top
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 2 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      (1 + ((ω ^ 4 : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1)) *
        mono ω fig (2 • Pi.single 2 1) := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 1 (2 • Pi.single 2 1) (by decide) (by decide),
    flipFactor_one]

/-- The formula of Chekhov and Fock for the bottom side: `X' 4` goes to `(1 + q X 1) X 4`. -/
theorem fig_bottom
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 4 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      (1 + ((ω ^ 4 : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1)) *
        mono ω fig (2 • Pi.single 4 1) := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 1 (2 • Pi.single 4 1) (by decide) (by decide),
    flipFactor_one]


/-- The formula of Chekhov and Fock for the left side: `X' 5` goes to
`(1 + q (X 1)⁻¹)⁻¹ X 5`. -/
theorem fig_left
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 5 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      (1 + ((ω ^ 4 : Rˣ) : R) • (mono ω fig (2 • Pi.single 1 1))⁻¹)⁻¹ *
        mono ω fig (2 • Pi.single 5 1) := by
  have hform : Surface.edgeForm fig (2 • Pi.single 1 1) (2 • Pi.single 5 1) = 4 := by
    rw [Surface.edgeForm_apply]
    decide
  have hmul := ChekhovFock.toFractionField_monomial_mul (R := R) ω fig (2 • Pi.single 1 1)
    (2 • Pi.single 5 1)
  rw [hform] at hmul
  have hu : (((ω ^ 4)⁻¹ : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1) ≠ 0 :=
    fun h0 => ChekhovFock.toFractionField_monomial_ne_zero ω fig _
      ((Units.isUnit _).smul_eq_zero.mp h0)
  have h2 : mono ω fig (2 • Pi.single 1 1 + 2 • Pi.single 5 1) =
      (((ω ^ 4)⁻¹ : Rˣ) : R) •
        (mono ω fig (2 • Pi.single 1 1) * mono ω fig (2 • Pi.single 5 1)) := by
    unfold mono
    rw [hmul, smul_smul, ← Units.val_mul, ← zpow_natCast ω 4]
    norm_num
  rw [fig_value_of_eq ω θ h _ (by decide) x hx (-1) (2 • Pi.single 1 1 + 2 • Pi.single 5 1)
    (by decide) (by decide), flipFactor_neg_one, h2, ← smul_mul_assoc, ← mul_assoc,
    ChekhovFock.inv_one_add_mul_self hu]
  have h3 := ChekhovFock.inv_units_smul ((ω ^ 4)⁻¹) (mono ω fig (2 • Pi.single 1 1))
  rw [inv_inv] at h3
  rw [h3]

/-- The formula of Chekhov and Fock for the right side: `X' 3` goes to
`(1 + q (X 1)⁻¹)⁻¹ X 3`. -/
theorem fig_right
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 3 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      (1 + ((ω ^ 4 : Rˣ) : R) • (mono ω fig (2 • Pi.single 1 1))⁻¹)⁻¹ *
        mono ω fig (2 • Pi.single 3 1) := by
  have hform : Surface.edgeForm fig (2 • Pi.single 1 1) (2 • Pi.single 3 1) = 4 := by
    rw [Surface.edgeForm_apply]
    decide
  have hmul := ChekhovFock.toFractionField_monomial_mul (R := R) ω fig (2 • Pi.single 1 1)
    (2 • Pi.single 3 1)
  rw [hform] at hmul
  have hu : (((ω ^ 4)⁻¹ : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1) ≠ 0 :=
    fun h0 => ChekhovFock.toFractionField_monomial_ne_zero ω fig _
      ((Units.isUnit _).smul_eq_zero.mp h0)
  have h2 : mono ω fig (2 • Pi.single 1 1 + 2 • Pi.single 3 1) =
      (((ω ^ 4)⁻¹ : Rˣ) : R) •
        (mono ω fig (2 • Pi.single 1 1) * mono ω fig (2 • Pi.single 3 1)) := by
    unfold mono
    rw [hmul, smul_smul, ← Units.val_mul, ← zpow_natCast ω 4]
    norm_num
  rw [fig_value_of_eq ω θ h _ (by decide) x hx (-1) (2 • Pi.single 1 1 + 2 • Pi.single 3 1)
    (by decide) (by decide), flipFactor_neg_one, h2, ← smul_mul_assoc, ← mul_assoc,
    ChekhovFock.inv_one_add_mul_self hu]
  have h3 := ChekhovFock.inv_units_smul ((ω ^ 4)⁻¹) (mono ω fig (2 • Pi.single 1 1))
  rw [inv_inv] at h3
  rw [h3]


/-! ### The blocks of Bonahon and Wong -/

/-- Block (1)(a) of Bonahon and Wong, for an arc from the top side to the right side: the
monomial `[Z' 2 Z' 3]` goes to `[Z 2 Z 1 Z 3]`. -/
theorem block_one_a
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 2 1 + Pi.single 3 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      mono ω fig (Pi.single 2 1 + Pi.single 1 1 + Pi.single 3 1) := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (Pi.single 2 1 + Pi.single 1 1 + Pi.single 3 1)
    (by decide) (by decide), flipFactor_zero, one_mul]

/-- Block (3)(a) of Bonahon and Wong, for an arc from the top side to the left side: the
monomial `[Z' 2 Z' 1 Z' 5]` goes to `[Z 2 Z 5]`. -/
theorem block_three_a
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 2 1 + Pi.single 1 1 + Pi.single 5 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      mono ω fig (Pi.single 2 1 + Pi.single 5 1) := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (Pi.single 2 1 + Pi.single 5 1)
    (by decide) (by decide), flipFactor_zero, one_mul]

/-- Block (1)(b) of Bonahon and Wong: the monomial `[Z' 2 (Z' 3)⁻¹]` goes to the sum
`[Z 2 Z 1 (Z 3)⁻¹] + [Z 2 (Z 1)⁻¹ (Z 3)⁻¹]`, a polynomial although the coordinate change has
denominators. -/
theorem block_one_b
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 2 1 - Pi.single 3 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      mono ω fig (Pi.single 2 1 + Pi.single 1 1 - Pi.single 3 1) +
        mono ω fig (Pi.single 2 1 - Pi.single 1 1 - Pi.single 3 1) := by
  have hform : Surface.edgeForm fig (2 • Pi.single 1 1)
      (Pi.single 2 1 - Pi.single 1 1 - Pi.single 3 1) = -4 := by
    rw [Surface.edgeForm_apply]
    decide
  have hsum : (2 • Pi.single 1 1 + (Pi.single 2 1 - Pi.single 1 1 - Pi.single 3 1) : Fin 6 → ℤ) =
      Pi.single 2 1 + Pi.single 1 1 - Pi.single 3 1 := by
    decide
  have hmul := ChekhovFock.toFractionField_monomial_mul (R := R) ω fig (2 • Pi.single 1 1)
    (Pi.single 2 1 - Pi.single 1 1 - Pi.single 3 1)
  rw [hform, hsum] at hmul
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 1 (Pi.single 2 1 - Pi.single 1 1 - Pi.single 3 1)
    (by decide) (by decide), flipFactor_one, add_mul, one_mul, smul_mul_assoc, add_comm]
  congr 1
  unfold mono
  rw [hmul, smul_smul, ← Units.val_mul, ← zpow_natCast ω 4]
  norm_num

/-- Block (3)(b) of Bonahon and Wong: the sum `[(Z' 2)⁻¹ Z' 1 Z' 5] + [(Z' 2)⁻¹ (Z' 1)⁻¹ Z' 5]`
goes to the monomial `[(Z 2)⁻¹ Z 5]`: the denominators of the two terms cancel. -/
theorem block_three_b
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (-Pi.single 2 1 + Pi.single 1 1 + Pi.single 5 1) +
        mono ω (Surface.flipSide fig 0 0 1 0) (-Pi.single 2 1 - Pi.single 1 1 + Pi.single 5 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      mono ω fig (-Pi.single 2 1 + Pi.single 5 1) := by
  have hk₁ : (-Pi.single 2 1 + Pi.single 1 1 + Pi.single 5 1 : Fin 6 → ℤ) ∈
      Surface.balancedExponents (Surface.flipSide fig 0 0 1 0) := by
    intro f
    fin_cases f <;> decide
  have hk₂ : (-Pi.single 2 1 - Pi.single 1 1 + Pi.single 5 1 : Fin 6 → ℤ) ∈
      Surface.balancedExponents (Surface.flipSide fig 0 0 1 0) := by
    intro f
    fin_cases f <;> decide
  have hx₁ := fig_value_of_eq ω θ h _ (by decide)
    ⟨_, ChekhovFock.toFractionField_mem_balancedFraction ω _
      (ChekhovFock.monomial_mem_balanced ω _ hk₁)⟩ rfl (-1) (-Pi.single 2 1 + Pi.single 5 1)
    (by decide) (by decide)
  have hx₂ := fig_value_of_eq ω θ h _ (by decide)
    ⟨_, ChekhovFock.toFractionField_mem_balancedFraction ω _
      (ChekhovFock.monomial_mem_balanced ω _ hk₂)⟩ rfl (-1)
    (2 • Pi.single 1 1 + (-Pi.single 2 1 + Pi.single 5 1)) (by decide) (by decide)
  have hsplit : x = ⟨_, ChekhovFock.toFractionField_mem_balancedFraction ω _
      (ChekhovFock.monomial_mem_balanced ω _ hk₁)⟩ +
      ⟨_, ChekhovFock.toFractionField_mem_balancedFraction ω _
        (ChekhovFock.monomial_mem_balanced ω _ hk₂)⟩ :=
    Subtype.ext hx
  have hform : Surface.edgeForm fig (2 • Pi.single 1 1) (-Pi.single 2 1 + Pi.single 5 1) = 4 := by
    rw [Surface.edgeForm_apply]
    decide
  have hmul := ChekhovFock.toFractionField_monomial_mul (R := R) ω fig (2 • Pi.single 1 1)
    (-Pi.single 2 1 + Pi.single 5 1)
  rw [hform] at hmul
  have h2 : mono ω fig (2 • Pi.single 1 1 + (-Pi.single 2 1 + Pi.single 5 1)) =
      (((ω ^ 4)⁻¹ : Rˣ) : R) •
        (mono ω fig (2 • Pi.single 1 1) * mono ω fig (-Pi.single 2 1 + Pi.single 5 1)) := by
    unfold mono
    rw [hmul, smul_smul, ← Units.val_mul, ← zpow_natCast ω 4]
    norm_num
  have hne : 1 + (((ω ^ 4)⁻¹ : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1) ≠ 0 :=
    ChekhovFock.one_add_smul_toFractionField_monomial_ne_zero ω fig _ (by decide)
  rw [hsplit, map_add, Subalgebra.coe_add, hx₁, hx₂, flipFactor_neg_one, h2, ← mul_add,
    ← smul_mul_assoc]
  have h3 : mono ω fig (-Pi.single 2 1 + Pi.single 5 1) +
      (((ω ^ 4)⁻¹ : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1) *
        mono ω fig (-Pi.single 2 1 + Pi.single 5 1) =
      (1 + (((ω ^ 4)⁻¹ : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1)) *
        mono ω fig (-Pi.single 2 1 + Pi.single 5 1) := by
    rw [add_mul, one_mul]
  rw [h3, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]


/-- The fourth power of the generator of the top side: `(X' 2) ^ 2` goes to
`(1 + q X 1) (1 + q ^ 3 X 1) (X 2) ^ 2`, the product of two consecutive factors. -/
theorem fig_top_sq
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (4 • Pi.single 2 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      (1 + ((ω ^ 4 : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1)) *
          (1 + (((ω ^ 4) ^ 3 : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1)) *
        mono ω fig (4 • Pi.single 2 1) := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 2 (4 • Pi.single 2 1) (by decide) (by decide),
    flipFactor_two]

/-- Hiatt's coordinate change does not send the square of the generator of the new diagonal to
the square of the generator of the old diagonal. -/
theorem fig_diag_ne
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 1 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) ≠
      mono ω fig (2 • Pi.single 1 1) := by
  rw [fig_diag ω θ h x hx, mono, ChekhovFock.inv_toFractionField_monomial]
  intro h0
  have h1 := congrFun (ChekhovFock.monomial_injective ω fig (toFractionField_injective h0)) 1
  revert h1
  decide

/-- Away from the square nothing changes: the square of the generator of the label `0`, which
is not an edge of the square, goes to the square of the generator of the same label. -/
theorem fig_outside
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
      mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 0 1)) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
      mono ω fig (2 • Pi.single 0 1) := by
  rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (2 • Pi.single 0 1) (by decide) (by decide),
    flipFactor_zero, one_mul]

end Values

/-- **The corner blocks of Lemma 29 of Bonahon and Wong.** The central element of a vertex is the
Weyl ordered product of the generators of the edges ending at the vertex, and in the proof that
Hiatt's isomorphism matches these elements each corner of the square contributes one block. On
the square of Figure 25 the four blocks are matched: at the upper right and lower left corners,
where the old diagonal ends, `[Z' 2 Z' 3]` goes to `[Z 2 Z 1 Z 3]` and `[Z' 4 Z' 5]` to
`[Z 4 Z 1 Z 5]`; at the upper left and lower right corners, where the new diagonal ends,
`[Z' 5 Z' 1 Z' 2]` goes to `[Z 5 Z 2]` and `[Z' 3 Z' 1 Z' 4]` to `[Z 3 Z 4]`. -/
theorem fig_corners {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (θ : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0) ≃ₐ[R]
      ChekhovFock.balancedFraction ω fig)
    (h : ChekhovFock.IsHiattFlip ω fig (Surface.flipSide fig 0 0 1 0) 0 0 1 0 θ)
    (x : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0)) :
    ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
        mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 2 1 + Pi.single 3 1) →
      (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
        mono ω fig (Pi.single 2 1 + Pi.single 1 1 + Pi.single 3 1)) ∧
    ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
        mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 4 1 + Pi.single 5 1) →
      (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
        mono ω fig (Pi.single 4 1 + Pi.single 1 1 + Pi.single 5 1)) ∧
    ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
        mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 5 1 + Pi.single 1 1 + Pi.single 2 1) →
      (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
        mono ω fig (Pi.single 5 1 + Pi.single 2 1)) ∧
    ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
        mono ω (Surface.flipSide fig 0 0 1 0) (Pi.single 3 1 + Pi.single 1 1 + Pi.single 4 1) →
      (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
        mono ω fig (Pi.single 3 1 + Pi.single 4 1)) := by
  refine ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_, fun hx => ?_⟩
  · rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (Pi.single 2 1 + Pi.single 1 1 + Pi.single 3 1)
      (by decide) (by decide), flipFactor_zero, one_mul]
  · rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (Pi.single 4 1 + Pi.single 1 1 + Pi.single 5 1)
      (by decide) (by decide), flipFactor_zero, one_mul]
  · rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (Pi.single 5 1 + Pi.single 2 1) (by decide)
      (by decide), flipFactor_zero, one_mul]
  · rw [fig_value_of_eq ω θ h _ (by decide) x hx 0 (Pi.single 3 1 + Pi.single 4 1) (by decide)
      (by decide), flipFactor_zero, one_mul]

/-- **The formulas of Chekhov and Fock, for an actual isomorphism.** For the square of Figure 25
there is an isomorphism that is Hiatt's coordinate change, and it sends the squares `X' 1`,
`X' 2`, `X' 5` of the generators of the new diagonal, of the top side and of the left side to
`(X 1)⁻¹`, `(1 + q X 1) X 2` and `(1 + q (X 1)⁻¹)⁻¹ X 5`, where `q = ω ^ 4`. -/
theorem exists_isHiattFlip_fig_chekhovFock {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) :
    ∃ θ : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0) ≃ₐ[R]
        ChekhovFock.balancedFraction ω fig,
      ChekhovFock.IsHiattFlip ω fig (Surface.flipSide fig 0 0 1 0) 0 0 1 0 θ ∧
      ∀ x : ChekhovFock.balancedFraction ω (Surface.flipSide fig 0 0 1 0),
        ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
            mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 1 1) →
          (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
            (mono ω fig (2 • Pi.single 1 1))⁻¹) ∧
        ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
            mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 2 1) →
          (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
            (1 + ((ω ^ 4 : Rˣ) : R) • mono ω fig (2 • Pi.single 1 1)) *
              mono ω fig (2 • Pi.single 2 1)) ∧
        ((x : QuantumTorus.FractionField R ω (Surface.edgeForm (Surface.flipSide fig 0 0 1 0))) =
            mono ω (Surface.flipSide fig 0 0 1 0) (2 • Pi.single 5 1) →
          (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm fig)) =
            (1 + ((ω ^ 4 : Rˣ) : R) • (mono ω fig (2 • Pi.single 1 1))⁻¹)⁻¹ *
              mono ω fig (2 • Pi.single 5 1)) := by
  have h := isHiattFlip_hiattFlipEquiv ω fig 0 0 1 0 (by decide) rfl (by decide)
  exact ⟨_, h, fun x => ⟨fig_diag ω _ h x, fig_top ω _ h x, fig_left ω _ h x⟩⟩

/-- **The Reflexivity Relation.** Let the diagonal of the square of the faces `f₁`, `f₂` be a
side at these two places only, let `side'` be the labelling after the diagonal exchange and
`side''` the labelling after a second exchange of the same diagonal, which is `side` with the two
faces exchanged. Then Hiatt's coordinate change of the first exchange after that of the second
sends the monomial of `side''` with a balanced exponent `k` to the monomial of `side` with the
same exponent: exchanging twice changes nothing. -/
theorem isHiattFlip_isHiattFlip_monomial {F E : Type*} [Fintype F] [DecidableEq F]
    [DecidableEq E] {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (side side' side'' : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (θ : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side)
    (θ' : ChekhovFock.balancedFraction ω side'' ≃ₐ[R] ChekhovFock.balancedFraction ω side')
    (h : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    (h' : ChekhovFock.IsHiattFlip ω side' side'' f₁ k₁ f₂ k₂ θ') (k : E → ℤ)
    (hk : k ∈ Surface.balancedExponents side'') (x : ChekhovFock.balancedFraction ω side'')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side'')) = mono ω side'' k) :
    (θ (θ' x) : QuantumTorus.FractionField R ω (Surface.edgeForm side)) = mono ω side k :=
  ChekhovFock.coe_flip_flip_monomial ω side side' side'' f₁ k₁ f₂ k₂ h.1 h.2.1 hi h.2.2.1
    h'.2.2.1 θ θ' (apply_eq_of_isHiattFlip h) (apply_eq_of_isHiattFlip h') k hk x hx

/-! ### The formula of Bonahon and Wong -/

/-- The generator of the edge `e` of the Chekhov–Fock algebra, in the skew field of fractions. -/
noncomputable def genFrac {F E : Type*} [Fintype F] [DecidableEq E] {R : Type*} [CommRing R]
    [IsDomain R] (ω : Rˣ) (side : F → Fin 3 → E) (e : E) :
    QuantumTorus.FractionField R ω (Surface.edgeForm side) :=
  toFractionField ω (Surface.edgeForm side) (ChekhovFock.gen ω side e : ChekhovFock R ω side)

/-- **The formula of Bonahon and Wong.** Let the diagonal `e₁` of the square of the faces
`f₁ = (e₁, e₂, e₅)` and `f₂ = (e₁, e₄, e₃)`, read counterclockwise from the diagonal, be a side
at these two places only, and let the four sides `e₂`, `e₃`, `e₄`, `e₅` of the square be
distinct edges. Write `Z' e` and `Z e` for the generators of the edge `e` after and before the
diagonal exchange. Then Hiatt's coordinate change sends a balanced element
`(Z' e₁ Z' e₂ Z' e₄) ^ n₁ (Z' e₂ Z' e₃) ^ n₂ (Z' e₄ Z' e₅) ^ n₃ (Z' e₂ ^ 2) ^ n₄ (Z' e₄ ^ 2) ^ n₅`
times `B'`, with `B'` a monomial in the edges away from the square, to
`(ω ^ 4 Z e₁ Z e₂ Z e₄ + (Z e₁)⁻¹ Z e₂ Z e₄) ^ n₁ (ω Z e₁ Z e₂ Z e₃) ^ n₂ (ω Z e₁ Z e₄ Z e₅) ^ n₃
(Z e₂ ^ 2 + ω ^ 4 Z e₁ ^ 2 Z e₂ ^ 2) ^ n₄ (Z e₄ ^ 2 + ω ^ 4 Z e₁ ^ 2 Z e₄ ^ 2) ^ n₅ B`, with `B`
the monomial with the exponent of `B'`. Every balanced monomial has this form, so for such a
square the definition gives back the description of Bonahon and Wong. -/
theorem isHiattFlip_bonahonWong {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E]
    {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F)
    (k₁ : Fin 3) (f₂ : F) (k₂ : Fin 3)
    (θ : ChekhovFock.balancedFraction ω side' ≃ₐ[R] ChekhovFock.balancedFraction ω side)
    (h : ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (e₁ e₂ e₃ e₄ e₅ : E) (h₁ : (fun i => side f₁ (k₁ + i)) = ![e₁, e₂, e₅])
    (h₂ : (fun i => side f₂ (k₂ + i)) = ![e₁, e₄, e₃]) (hne : [e₂, e₃, e₄, e₅].Nodup)
    (Z' : E → QuantumTorus.FractionField R ω (Surface.edgeForm side'))
    (hZ' : Z' = genFrac ω side')
    (Z : E → QuantumTorus.FractionField R ω (Surface.edgeForm side)) (hZ : Z = genFrac ω side)
    (n₁ n₂ n₃ n₄ n₅ : ℤ) (B : E → ℤ) (hB : ∀ e ∈ [e₁, e₂, e₃, e₄, e₅], B e = 0)
    (x : ChekhovFock.balancedFraction ω side')
    (hx : (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
      (Z' e₁ * Z' e₂ * Z' e₄) ^ n₁ * (Z' e₂ * Z' e₃) ^ n₂ * (Z' e₄ * Z' e₅) ^ n₃ *
        (Z' e₂ ^ 2) ^ n₄ * (Z' e₄ ^ 2) ^ n₅ * mono ω side' B) :
    (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
      (((ω ^ 4 : Rˣ) : R) • (Z e₁ * Z e₂ * Z e₄) + (Z e₁)⁻¹ * Z e₂ * Z e₄) ^ n₁ *
        ((ω : R) • (Z e₁ * Z e₂ * Z e₃)) ^ n₂ * ((ω : R) • (Z e₁ * Z e₄ * Z e₅)) ^ n₃ *
        (Z e₂ ^ 2 + ((ω ^ 4 : Rˣ) : R) • (Z e₁ ^ 2 * Z e₂ ^ 2)) ^ n₄ *
        (Z e₄ ^ 2 + ((ω ^ 4 : Rˣ) : R) • (Z e₁ ^ 2 * Z e₄ ^ 2)) ^ n₅ * mono ω side B := by
  have h10 : side f₁ k₁ = e₁ := by simpa using congrFun h₁ 0
  have h11 : side f₁ (k₁ + 1) = e₂ := congrFun h₁ 1
  have h12 : side f₁ (k₁ + 2) = e₅ := congrFun h₁ 2
  have h21 : side f₂ (k₂ + 1) = e₄ := congrFun h₂ 1
  have h22 : side f₂ (k₂ + 2) = e₃ := congrFun h₂ 2
  have hne' : e₂ ≠ e₃ ∧ e₂ ≠ e₄ ∧ e₂ ≠ e₅ ∧ e₃ ≠ e₄ ∧ e₃ ≠ e₅ ∧ e₄ ≠ e₅ := by
    simpa [not_or, and_assoc] using hne
  subst hZ' hZ
  exact ChekhovFock.coe_flip_bonahonWong ω side side' f₁ k₁ f₂ k₂ h.1 h.2.1 hi h.2.2.1 e₁ e₂ e₃
    e₄ e₅ h10 h11 h12 h21 h22 hne' θ.toAlgHom (apply_eq_of_isHiattFlip h) (genFrac ω side')
    (fun e => by rw [genFrac, ChekhovFock.coe_gen]) (genFrac ω side)
    (fun e => by rw [genFrac, ChekhovFock.coe_gen]) n₁ n₂ n₃ n₄ n₅ B
    ⟨hB e₁ (by simp), hB e₂ (by simp), hB e₃ (by simp), hB e₄ (by simp), hB e₅ (by simp)⟩ x hx

/-- The identity labelling is not a diagonal exchange: no isomorphism is Hiatt's coordinate
change from the square of Figure 25 to itself. -/
theorem not_isHiattFlip_fig_fig {R : Type*} [CommRing R] [IsDomain R] (ω : Rˣ)
    (θ : ChekhovFock.balancedFraction ω fig ≃ₐ[R] ChekhovFock.balancedFraction ω fig) :
    ¬ ChekhovFock.IsHiattFlip ω fig fig 0 0 1 0 θ := by
  intro h
  have h1 := h.2.2.1
  revert h1
  decide

end Skein.HiattFlipSanity
