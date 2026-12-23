import Canon.RepresentationTheory.GeometricLanglands.LocSys.Ramified
import Mathlib.Algebra.MonoidAlgebra.Grading

noncomputable section

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys.Ramified

open AlgebraicGeometry

/-- The base ring `A = ℚ[s]` of `𝔸¹`, `ℕ`-graded by the degree in `s`. -/
abbrev baseRing : Type := AddMonoidAlgebra ℚ ℕ

/-- The total ring `B = ℚ[s, t, t⁻¹]` of `P = 𝔸¹ × 𝔾_m`, `sⁿ tᵐ = single (n, m) 1`. -/
abbrev totalRing : Type := AddMonoidAlgebra ℚ (ℕ × ℤ)

/-- The `ℂ*`-weight `n + m` of the monomial `sⁿ tᵐ` of `B`. -/
def weight : ℕ × ℤ →+ ℤ :=
  (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.fst ℕ ℤ) + AddMonoidHom.snd ℕ ℤ

/-- The projection `P = 𝔸¹ × 𝔾_m → 𝔸¹`, `s ↦ s`. -/
instance baseAlgebra : Algebra baseRing totalRing :=
  (AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ)).toRingHom.toAlgebra

theorem algebraMap_single (n : ℕ) (r : ℚ) :
    algebraMap baseRing totalRing (AddMonoidAlgebra.single n r) =
      AddMonoidAlgebra.single (n, 0) r := by
  show AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ) _ = _
  simp [AddMonoidAlgebra.mapDomain_single]

instance : IsScalarTower ℚ baseRing totalRing :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ)).commutes r).symm

/-- The `ℚ`-points of `G = 𝔾_m` (a synonym of `ℚˣ`, so that it does not act on `B` by
scalars). -/
def GmPoints : Type := ℚˣ

instance : CommGroup GmPoints := inferInstanceAs (CommGroup ℚˣ)

/-- The unit of `ℚ` underlying a point of `𝔾_m`. -/
def GmPoints.unit (c : GmPoints) : ℚˣ := c

/-- The character `sⁿ tᵐ ↦ cᵐ sⁿ tᵐ` of the monomials of `B`. -/
def scaleChar (c : GmPoints) : Multiplicative (ℕ × ℤ) →* totalRing where
  toFun x := AddMonoidAlgebra.single x.toAdd ((c.unit ^ x.toAdd.2 : ℚˣ) : ℚ)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' x y := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, Prod.snd_add, zpow_add, Units.val_mul]

/-- The automorphism `t ↦ c t` of `B` (right translation of `𝔾_m` by `c`). -/
def scale (c : GmPoints) : totalRing →ₐ[ℚ] totalRing :=
  AddMonoidAlgebra.lift ℚ totalRing (ℕ × ℤ) (scaleChar c)

theorem scale_single (c : GmPoints) (x : ℕ × ℤ) (r : ℚ) :
    scale c (AddMonoidAlgebra.single x r) =
      AddMonoidAlgebra.single x (r * ((c.unit ^ x.2 : ℚˣ) : ℚ)) := by
  rw [scale, AddMonoidAlgebra.lift_single]
  simp [scaleChar, AddMonoidAlgebra.smul_single]

theorem scale_one : scale 1 = AlgHom.id ℚ totalRing := by
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [scale_single]
  simp [show (1 : GmPoints).unit = 1 from rfl]

theorem scale_mul (c d : GmPoints) : scale (c * d) = (scale c).comp (scale d) := by
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, scale_single, scale_single, scale_single,
    show (c * d).unit = c.unit * d.unit from rfl, mul_zpow, Units.val_mul]
  ring_nf

/-- The coefficients of `c • b`: `(c • b)(n, m) = cᵐ b(n, m)`. -/
theorem scale_coeff (c : GmPoints) (b : totalRing) (x : ℕ × ℤ) :
    (scale c b).coeff x = ((c.unit ^ x.2 : ℚˣ) : ℚ) * b.coeff x := by
  induction b using AddMonoidAlgebra.induction_on with
  | of y =>
    rw [show AddMonoidAlgebra.of ℚ (ℕ × ℤ) (.ofAdd y) = AddMonoidAlgebra.single y 1 from rfl,
      scale_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  | add b b' hb hb' => simp [AddMonoidAlgebra.coeff_add, hb, hb', mul_add]
  | smul r b hb => simp [AddMonoidAlgebra.coeff_smul, hb, mul_left_comm]

/-- `G = 𝔾_m` acting on `P = 𝔸¹ × 𝔾_m` by right translation, `t ↦ c t`. -/
instance gmAction : MulSemiringAction GmPoints totalRing where
  smul c b := scale c b
  one_smul b := by
    show scale 1 b = b
    rw [scale_one]; rfl
  mul_smul c d b := by
    show scale (c * d) b = scale c (scale d b)
    rw [scale_mul]; rfl
  smul_zero c := map_zero (scale c)
  smul_add c := map_add (scale c)
  smul_one c := map_one (scale c)
  smul_mul c := map_mul (scale c)

theorem scale_algebraMap (c : GmPoints) (a : baseRing) :
    scale c (algebraMap baseRing totalRing a) = algebraMap baseRing totalRing a := by
  have h : (scale c).comp (AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ)) =
      AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ) := by
    refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
    have h1 := algebraMap_single n 1
    rw [AlgHom.comp_apply]
    erw [h1, scale_single]
    simp
  exact DFunLike.congr_fun h a

/-- `G` acts by `A`-algebra maps: it fixes the base. -/
instance : SMulCommClass GmPoints baseRing totalRing where
  smul_comm c a b := by
    show scale c (a • b) = a • scale c b
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, scale_algebraMap]

/-- The trivial `𝔾_m`-torsor `P = 𝔸¹ × 𝔾_m → 𝔸¹` over `ℚ` is `ℂ*`-equivariant, for `ℂ*` acting with
weight `1` on the base coordinate `s` and on the fibre coordinate `t` (`ℂ*`-grading `sⁿ tᵐ ↦ n + m`
of `B = ℚ[s, t, t⁻¹]`, degree grading of `A = ℚ[s]`): the projection preserves degrees, and the
right translations `t ↦ c t` of `G = 𝔾_m` (its `ℚ`-points) preserve them too.
See more: ginzburg-perverse-loop-group, §7.2, unnumbered (p. 78, prose). -/
theorem trivialGmTorsor_isGradedEquivariant :
    PrincipalBundle.IsGradedEquivariant GmPoints (AddMonoidAlgebra.grade ℚ : ℕ → _)
      (AddMonoidAlgebra.gradeBy ℚ (weight : ℕ × ℤ → ℤ)) where
  algebraMap_mem n a ha := by
    obtain ⟨r, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' ℚ n a).1 ha
    have h := AddMonoidAlgebra.single_mem_gradeBy (weight : ℕ × ℤ → ℤ) ((n : ℕ), (0 : ℤ)) r
    rw [show weight ((n : ℕ), (0 : ℤ)) = (n : ℤ) by simp [weight]] at h
    convert h using 1
    exact algebraMap_single n r
  smul_mem c n b hb := by
    intro x hx
    apply hb x
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h0
    apply hx
    show (scale c b).coeff x = 0
    rw [scale_coeff, h0, mul_zero]

end RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys.Ramified
