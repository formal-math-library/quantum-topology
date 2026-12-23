import Canon.RepresentationTheory.GeometricLanglands.LocSys.Ramified
import Mathlib.Algebra.MonoidAlgebra.Grading

noncomputable section

universe w v u₁ v₁ u

open CategoryTheory TensorProduct MvPolynomial
open scoped PowerSeries LinearAlgebra.Projectivization MatrixGroups

namespace AlgebraicGeometry.RamifiedSanity

/-- The trivial group acting trivially on a ring. -/
instance punitMulSemiringAction (B : Type*) [Semiring B] : MulSemiringAction PUnit B where
  smul _ b := b
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

/-- The trivial action commutes with every scalar action. -/
instance punitSMulCommClass (A B : Type*) [CommSemiring A] [Semiring B] [Algebra A B] :
    SMulCommClass PUnit A B := ⟨fun _ _ _ => rfl⟩

/-- `k[x, y]`. -/
abbrev A2 : Type := MvPolynomial (Fin 2) ℚ

/-- `k[x, y, z]`. -/
abbrev B3 : Type := MvPolynomial (Fin 3) ℚ

/-- `k[x, y] → k[x, y, z]`, `x ↦ x`, `y ↦ y`. -/
instance algebraA2B3 : Algebra A2 B3 :=
  (rename Fin.castSucc : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ).toRingHom.toAlgebra

theorem algebraMap_A2_B3 (a : A2) : algebraMap A2 B3 a = rename Fin.castSucc a := rfl

instance : IsScalarTower ℚ A2 B3 :=
  IsScalarTower.of_algebraMap_eq fun r => (rename_C Fin.castSucc r).symm

/-- The lift `δ ↦ δ̃ + x δ(y) ∂_z` of vector fields of `k[x, y]` to `k[x, y, z]`. -/
def twistedLift (δ : Derivation ℚ A2 A2) : Derivation ℚ B3 B3 :=
  mkDerivation ℚ ![algebraMap A2 B3 (δ (X 0)), algebraMap A2 B3 (δ (X 1)),
    X 0 * algebraMap A2 B3 (δ (X 1))]

theorem twistedLift_algebraMap (δ : Derivation ℚ A2 A2) (a : A2) :
    twistedLift δ (algebraMap A2 B3 a) = algebraMap A2 B3 (δ a) := by
  have h : (twistedLift δ).compAlgebraMap A2 = (Algebra.linearMap A2 B3).compDer δ := by
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [twistedLift, algebraMap_A2_B3, rename_X]
  exact DFunLike.congr_fun h a

/-- The connection `∇ = d + x dy ⊗ ∂_z` (group `PUnit`), of curvature `dx ∧ dy ⊗ ∂_z ≠ 0`. -/
def twistedConnection : Derivation ℚ A2 A2 →ₗ[A2] PrincipalBundle.atiyahAlgebra PUnit ℚ A2 B3 where
  toFun δ := ⟨(twistedLift δ, δ), show _ ∧ _ from ⟨fun _ _ => rfl, twistedLift_algebraMap δ⟩⟩
  map_add' δ δ' := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show twistedLift (δ + δ') = twistedLift δ + twistedLift δ'
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [twistedLift, mul_add]
  map_smul' a δ := by
    refine Subtype.ext (Prod.ext ?_ rfl)
    show twistedLift (a • δ) = a • twistedLift δ
    apply MvPolynomial.derivation_ext
    intro i
    fin_cases i <;> simp [twistedLift, Algebra.smul_def, mul_left_comm]

/-- The trivial connection `∇δ = (δ, δ)` on `Spec A → Spec A` (group `PUnit`). -/
def trivialConnection : Derivation ℚ A2 A2 →ₗ[A2] PrincipalBundle.atiyahAlgebra PUnit ℚ A2 A2 where
  toFun δ := ⟨(δ, δ), show _ ∧ _ from ⟨fun _ _ => rfl, fun _ => rfl⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `S₂` permuting the two points of `Spec (k × k)`: `(σ f)(i) = f(σ⁻¹ i)`. -/
instance permFunAction : MulSemiringAction (Equiv.Perm (Fin 2)) (Fin 2 → ℚ) where
  smul σ f := f ∘ ⇑σ⁻¹
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_zero _ := rfl
  smul_add _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

instance : SMulCommClass (Equiv.Perm (Fin 2)) ℚ (Fin 2 → ℚ) := ⟨fun _ _ _ => rfl⟩

/-- The sign character of `S₂` on `k`. -/
def signRep : Representation ℚ (Equiv.Perm (Fin 2)) ℚ :=
  (Algebra.lsmul ℚ ℚ ℚ).toRingHom.toMonoidHom.comp
    ((Int.castRingHom ℚ).toMonoidHom.comp ((Units.coeHom ℤ).comp Equiv.Perm.sign))

theorem perm_fin_two (σ : Equiv.Perm (Fin 2)) : σ = 1 ∨ σ = Equiv.swap 0 1 := by
  revert σ; decide

theorem swap_smul_vec (a b : ℚ) : Equiv.swap (0 : Fin 2) 1 • (![a, b] : Fin 2 → ℚ) = ![b, a] := by
  funext i; fin_cases i <;> rfl

theorem signRep_swap (x : ℚ) : signRep (Equiv.swap 0 1) x = -x := by
  simp [signRep]

/-- The trivial `ℂ*`-action on `k × k`: everything in degree `0`. -/
def trivialGrading : ℤ → Submodule ℚ (Fin 2 → ℚ) := fun n => if n = 0 then ⊤ else ⊥

/-- The constant group prestack `ℤ/2` on the one-object category. -/
abbrev constZTwo : Discrete PUnit.{1} ⥤ GrpCat.{0} :=
  (Functor.const _).obj (GrpCat.of (Multiplicative (ZMod 2)))

/-- The group prestack `c ↦ c` on `GrpCat`. -/
abbrev idGrp : GrpCat.{0} ⥤ GrpCat.{0} := 𝟭 _

/-- Reduction `ℤ → ℤ/2` as a morphism of `GrpCat`. -/
def redTwo : GrpCat.of (Multiplicative ℤ) ⟶ GrpCat.of (Multiplicative (ZMod 2)) :=
  GrpCat.ofHom (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))

/-- The point of `BG` for `G = ℤ`. -/
abbrev ptZ : ActionCategory (Multiplicative ℤ) PUnit.{1} :=
  ActionCategory.objEquiv (Multiplicative ℤ) PUnit.{1} PUnit.unit

/-- The line `[e₀] = [1 : 0] ∈ ℙ¹(k)`. -/
def lineE0 (k : Type) [Field k] : ℙ k (Fin 2 → k) :=
  Projectivization.mk k ![1, 0] fun h => by simpa using congrFun h 0

/-- The line `[e₁] = [0 : 1] ∈ ℙ¹(k)`. -/
def lineE1 (k : Type) [Field k] : ℙ k (Fin 2 → k) :=
  Projectivization.mk k ![0, 1] fun h => by simpa using congrFun h 1

theorem lineE1_ne_lineE0 (k : Type) [Field k] : lineE1 k ≠ lineE0 k := by
  intro h
  rw [lineE1, lineE0, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h1 := congrFun ha 1
  simp at h1

/-- An upper unitriangular matrix fixes `[e₀]`. -/
theorem sl2_smul_lineE0 {k : Type} [Field k] (g : SL(2, k))
    (h0 : (g : Matrix (Fin 2) (Fin 2) k) 0 0 = 1) (h1 : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0) :
    g • lineE0 k = lineE0 k := by
  unfold lineE0
  rw [Projectivization.smul_mk]
  congr 1
  ext j
  fin_cases j <;>
    simp [Matrix.SpecialLinearGroup.smul_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0, h1]

theorem sl2_smul_eq_lineE0_iff {k : Type} [Field k] (g : SL(2, k))
    (h0 : (g : Matrix (Fin 2) (Fin 2) k) 0 0 = 1) (h1 : (g : Matrix (Fin 2) (Fin 2) k) 1 0 = 0)
    (l : ℙ k (Fin 2 → k)) : g • l = lineE0 k ↔ l = lineE0 k := by
  constructor
  · intro h
    rw [← inv_smul_smul g l, h, inv_smul_eq_iff, sl2_smul_lineE0 g h0 h1]
  · intro h
    rw [h, sl2_smul_lineE0 g h0 h1]

/-- The trivial connection on the trivial bundle is flat. -/
theorem trivialConnection_flat :
    trivialConnection ∈ PrincipalBundle.flatConnections PUnit ℚ A2 A2 :=
  ⟨LinearMap.ext fun _ => rfl, fun _ _ => rfl⟩

/-- `d + x dy ⊗ ∂_z` is a connection but not flat: its curvature on `(∂_x, ∂_y)` sends `z ↦ 1`. -/
theorem twistedConnection_not_flat :
    twistedConnection ∉ PrincipalBundle.flatConnections PUnit ℚ A2 B3 := by
  rintro ⟨-, h⟩
  have h2 := congrArg (fun D : Derivation ℚ B3 B3 => D (X 2)) (h (pderiv 0) (pderiv 1))
  simp [twistedConnection, twistedLift, Derivation.commutator_apply, pderiv_X] at h2

/-- For `Λ = ℤ` (`Loc_1 = 𝔾_m = Spec k[t^±]`), `P` sends the generator to the coordinate
`t = e^1 = AddMonoidAlgebra.of k ℤ 1`. -/
theorem universalFlatLineBundle_int_one :
    ((universalFlatLineBundle ℚ ℤ (Multiplicative.ofAdd 1) : AddMonoidAlgebra ℚ ℤ) =
      AddMonoidAlgebra.of ℚ ℤ (Multiplicative.ofAdd 1)) ∧
    ((universalFlatLineBundle ℚ ℤ (Multiplicative.ofAdd 1) : AddMonoidAlgebra ℚ ℤ) =
      AddMonoidAlgebra.single 1 1) :=
  ⟨rfl, rfl⟩

/-- Universality: the restriction of `P` to the `R`-point `χ : k[Λ] → R` of `Loc_1` is `χ`. -/
theorem universalFlatLineBundle_restrict {k Λ R : Type u} [CommRing k] [AddCommGroup Λ]
    [CommRing R] [Algebra k R] (χ : Multiplicative Λ →* Rˣ) :
    (Units.map ((AddMonoidAlgebra.lift k R Λ ((Units.coeHom R).comp χ) :
      AddMonoidAlgebra k Λ →+* R) : AddMonoidAlgebra k Λ →* R)).comp
        (universalFlatLineBundle k Λ) = χ := by
  ext x
  simp [universalFlatLineBundle]

/-- For the trivial `S₂`-torsor `Spec (k × k) → pt` and the sign character, `(1, -1) ⊗ 1` is a
section of the associated bundle. -/
theorem associatedSections_sign_mem :
    ((![1, -1] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∈
      PrincipalBundle.associatedSections ℚ (Fin 2 → ℚ) signRep := by
  simp only [PrincipalBundle.associatedSections, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  intro σ
  rcases perm_fin_two σ with rfl | rfl
  · simp [signRep]
  · simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
      MulSemiringAction.toAlgHom_apply, swap_smul_vec, signRep_swap]
    rw [show (![-1, 1] : Fin 2 → ℚ) = -![1, -1] by simp, neg_tmul, tmul_neg, neg_neg]

/-- `(1, 1) ⊗ 1` (an invariant of `S₂`) is no section for the sign character. -/
theorem associatedSections_sign_not_mem :
    ((![1, 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∉
      PrincipalBundle.associatedSections ℚ (Fin 2 → ℚ) signRep := by
  intro h
  simp only [PrincipalBundle.associatedSections, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at h
  have h' := congrArg (TensorProduct.rid ℚ (Fin 2 → ℚ)) (h (Equiv.swap 0 1))
  simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
    MulSemiringAction.toAlgHom_apply, swap_smul_vec, signRep_swap, TensorProduct.rid_tmul] at h'
  have h0 := congrFun h' 0
  norm_num at h0

/-- For the trivial grading, `(1, -1) ⊗ 1` lies in degree `0`. -/
theorem associatedSectionsDeg_sign_mem :
    ((![1, -1] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∈
      PrincipalBundle.associatedSectionsDeg ℚ signRep trivialGrading 0 :=
  Submodule.mem_inf.2 ⟨associatedSections_sign_mem,
    ⟨⟨![1, -1], by simp [trivialGrading]⟩ ⊗ₜ[ℚ] (1 : ℚ), rfl⟩⟩

/-- `(1, 1) ⊗ 1 ∈ B_0 ⊗ V` is not in `Γ_P(V)_0` for the sign character. -/
theorem associatedSectionsDeg_sign_not_mem :
    ((![1, 1] : Fin 2 → ℚ) ⊗ₜ[ℚ] (1 : ℚ)) ∉
      PrincipalBundle.associatedSectionsDeg ℚ signRep trivialGrading 0 :=
  fun h => associatedSections_sign_not_mem (Submodule.mem_inf.1 h).1

/-- `Γ_P` on morphisms preserves degrees: `Γ_P(φ)` maps `Γ_P(V)_n` into `Γ_P(W)_n`. -/
theorem associatedSectionsMap_deg {G : Type*} [Group G] {k A B : Type u} [CommRing k]
    [CommRing A] [CommRing B] [Algebra k A] [Algebra A B] [Algebra k B] [IsScalarTower k A B]
    [MulSemiringAction G B] [SMulCommClass G A B] {V W : Type u} [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] {ρ : Representation k G V} {σ : Representation k G W}
    (φ : ρ.IntertwiningMap σ) (ℬ : ℤ → Submodule k B) (n : ℤ)
    (x : PrincipalBundle.associatedSections A B ρ)
    (hx : (x : B ⊗[k] V) ∈ PrincipalBundle.associatedSectionsDeg A ρ ℬ n) :
    (PrincipalBundle.associatedSectionsMap A B φ x : B ⊗[k] W) ∈
      PrincipalBundle.associatedSectionsDeg A σ ℬ n := by
  refine Submodule.mem_inf.2 ⟨(PrincipalBundle.associatedSectionsMap A B φ x).2, ?_⟩
  obtain ⟨y, hy⟩ := (Submodule.mem_inf.1 hx).2
  refine ⟨TensorProduct.map LinearMap.id φ.toLinearMap y, ?_⟩
  show _ = AlgebraTensorModule.map LinearMap.id φ.toLinearMap (x : B ⊗[k] V)
  rw [← hy]
  clear hy
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul b v => rfl
  | add y y' hy hy' => simp only [map_add, hy, hy']

/-- The base ring `A = ℚ[s]` of `𝔸¹`, `ℕ`-graded by the degree in `s`. -/
abbrev gmBase : Type := AddMonoidAlgebra ℚ ℕ

/-- The total ring `B = ℚ[s, t, t⁻¹]` of `P = 𝔸¹ × 𝔾_m`, `sⁿ tᵐ = single (n, m) 1`. -/
abbrev gmTotal : Type := AddMonoidAlgebra ℚ (ℕ × ℤ)

/-- The `ℂ*`-weight `n + m` of the monomial `sⁿ tᵐ` of `B`. -/
def gmWeight : ℕ × ℤ →+ ℤ :=
  (Nat.castAddMonoidHom ℤ).comp (AddMonoidHom.fst ℕ ℤ) + AddMonoidHom.snd ℕ ℤ

/-- The projection `P = 𝔸¹ × 𝔾_m → 𝔸¹`, `s ↦ s`. -/
instance gmBaseAlgebra : Algebra gmBase gmTotal :=
  (AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ)).toRingHom.toAlgebra

theorem gmAlgebraMap_single (n : ℕ) (r : ℚ) :
    algebraMap gmBase gmTotal (AddMonoidAlgebra.single n r) =
      AddMonoidAlgebra.single (n, 0) r := by
  show AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ) _ = _
  simp [AddMonoidAlgebra.mapDomain_single]

instance : IsScalarTower ℚ gmBase gmTotal :=
  IsScalarTower.of_algebraMap_eq fun r =>
    ((AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ)).commutes r).symm

/-- The `ℚ`-points of `G = 𝔾_m` (a synonym of `ℚˣ`, so that it does not act on `B` by
scalars). -/
def GmPoints : Type := ℚˣ

instance : CommGroup GmPoints := inferInstanceAs (CommGroup ℚˣ)

/-- The unit of `ℚ` underlying a point of `𝔾_m`. -/
def GmPoints.unit (c : GmPoints) : ℚˣ := c

/-- The character `sⁿ tᵐ ↦ cᵐ sⁿ tᵐ` of the monomials of `B`. -/
def gmScaleChar (c : GmPoints) : Multiplicative (ℕ × ℤ) →* gmTotal where
  toFun x := AddMonoidAlgebra.single x.toAdd ((c.unit ^ x.toAdd.2 : ℚˣ) : ℚ)
  map_one' := by simp [AddMonoidAlgebra.one_def]
  map_mul' x y := by
    rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, Prod.snd_add, zpow_add, Units.val_mul]

/-- The automorphism `t ↦ c t` of `B` (right translation of `𝔾_m` by `c`). -/
def gmScale (c : GmPoints) : gmTotal →ₐ[ℚ] gmTotal :=
  AddMonoidAlgebra.lift ℚ gmTotal (ℕ × ℤ) (gmScaleChar c)

theorem gmScale_single (c : GmPoints) (x : ℕ × ℤ) (r : ℚ) :
    gmScale c (AddMonoidAlgebra.single x r) =
      AddMonoidAlgebra.single x (r * ((c.unit ^ x.2 : ℚˣ) : ℚ)) := by
  rw [gmScale, AddMonoidAlgebra.lift_single]
  simp [gmScaleChar, AddMonoidAlgebra.smul_single]

theorem gmScale_one : gmScale 1 = AlgHom.id ℚ gmTotal := by
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [gmScale_single]
  simp [show (1 : GmPoints).unit = 1 from rfl]

theorem gmScale_mul (c d : GmPoints) : gmScale (c * d) = (gmScale c).comp (gmScale d) := by
  refine AddMonoidAlgebra.algHom_ext (fun x => ?_) (Subsingleton.elim _ _)
  rw [AlgHom.comp_apply, gmScale_single, gmScale_single, gmScale_single,
    show (c * d).unit = c.unit * d.unit from rfl, mul_zpow, Units.val_mul]
  ring_nf

/-- The coefficients of `c • b`: `(c • b)(n, m) = cᵐ b(n, m)`. -/
theorem gmScale_coeff (c : GmPoints) (b : gmTotal) (x : ℕ × ℤ) :
    (gmScale c b).coeff x = ((c.unit ^ x.2 : ℚˣ) : ℚ) * b.coeff x := by
  induction b using AddMonoidAlgebra.induction_on with
  | of y =>
    rw [show AddMonoidAlgebra.of ℚ (ℕ × ℤ) (.ofAdd y) = AddMonoidAlgebra.single y 1 from rfl,
      gmScale_single, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_single]
    by_cases h : y = x
    · subst h; simp
    · simp [h]
  | add b b' hb hb' => simp [AddMonoidAlgebra.coeff_add, hb, hb', mul_add]
  | smul r b hb => simp [AddMonoidAlgebra.coeff_smul, hb, mul_left_comm]

/-- `G = 𝔾_m` acting on `P = 𝔸¹ × 𝔾_m` by right translation, `t ↦ c t`. -/
instance gmAction : MulSemiringAction GmPoints gmTotal where
  smul c b := gmScale c b
  one_smul b := by
    show gmScale 1 b = b
    rw [gmScale_one]; rfl
  mul_smul c d b := by
    show gmScale (c * d) b = gmScale c (gmScale d b)
    rw [gmScale_mul]; rfl
  smul_zero c := map_zero (gmScale c)
  smul_add c := map_add (gmScale c)
  smul_one c := map_one (gmScale c)
  smul_mul c := map_mul (gmScale c)

theorem gmScale_algebraMap (c : GmPoints) (a : gmBase) :
    gmScale c (algebraMap gmBase gmTotal a) = algebraMap gmBase gmTotal a := by
  have h : (gmScale c).comp (AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ)) =
      AddMonoidAlgebra.mapDomainAlgHom ℚ ℚ (AddMonoidHom.inl ℕ ℤ) := by
    refine AddMonoidAlgebra.algHom_ext (fun n => ?_) (Subsingleton.elim _ _)
    have h1 := gmAlgebraMap_single n 1
    rw [AlgHom.comp_apply]
    erw [h1, gmScale_single]
    simp
  exact DFunLike.congr_fun h a

/-- `G` acts by `A`-algebra maps: it fixes the base. -/
instance : SMulCommClass GmPoints gmBase gmTotal where
  smul_comm c a b := by
    show gmScale c (a • b) = a • gmScale c b
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, gmScale_algebraMap]

/-- The trivial `𝔾_m`-torsor `P = 𝔸¹ × 𝔾_m → 𝔸¹` over `ℚ` is `ℂ*`-equivariant, for `ℂ*` acting with
weight `1` on the base coordinate `s` and on the fibre coordinate `t` (`ℂ*`-grading `sⁿ tᵐ ↦ n + m`
of `B = ℚ[s, t, t⁻¹]`, degree grading of `A = ℚ[s]`): the projection preserves degrees, and the
right translations `t ↦ c t` of `G = 𝔾_m` (its `ℚ`-points) preserve them too. -/
theorem trivialGmTorsor :
    PrincipalBundle.IsGradedEquivariant GmPoints (AddMonoidAlgebra.grade ℚ : ℕ → _)
      (AddMonoidAlgebra.gradeBy ℚ (gmWeight : ℕ × ℤ → ℤ)) where
  algebraMap_mem n a ha := by
    obtain ⟨r, rfl⟩ := (AddMonoidAlgebra.mem_grade_iff' ℚ n a).1 ha
    have h := AddMonoidAlgebra.single_mem_gradeBy (gmWeight : ℕ × ℤ → ℤ) ((n : ℕ), (0 : ℤ)) r
    rw [show gmWeight ((n : ℕ), (0 : ℤ)) = (n : ℤ) by simp [gmWeight]] at h
    convert h using 1
    exact gmAlgebraMap_single n r
  smul_mem c n b hb := by
    intro x hx
    apply hb x
    rw [Finsupp.mem_support_iff] at hx ⊢
    intro h0
    apply hx
    show (gmScale c b).coeff x = 0
    rw [gmScale_coeff, h0, mul_zero]

/-- The trivial representation of `𝔾_m` on `ℚ`. -/
abbrev gmTrivialRep : Representation ℚ GmPoints ℚ := Representation.trivial ℚ GmPoints ℚ

/-- The base coordinate `s = s¹ t⁰ ∈ B`. -/
abbrev gmS : gmTotal := AddMonoidAlgebra.single ((1 : ℕ), (0 : ℤ)) 1

/-- The `ℂ*`-grading of `B` of the trivial `𝔾_m`-torsor (weights `n + m`). -/
abbrev gmGrading : ℤ → Submodule ℚ gmTotal := AddMonoidAlgebra.gradeBy ℚ (gmWeight : ℕ × ℤ → ℤ)

/-- The grading of `B` by the fibre weight `m` alone (`sⁿ tᵐ ↦ m`). -/
abbrev gmFibreGrading : ℤ → Submodule ℚ gmTotal :=
  AddMonoidAlgebra.gradeBy ℚ (AddMonoidHom.snd ℕ ℤ : ℕ × ℤ → ℤ)

theorem gmS_smul (c : GmPoints) : c • gmS = gmS := by
  show gmScale c _ = _
  rw [gmScale_single]; simp

/-- `s ⊗ 1` is a section of the bundle associated with the trivial representation. -/
theorem gmS_tmul_mem :
    (gmS ⊗ₜ[ℚ] (1 : ℚ)) ∈ PrincipalBundle.associatedSections gmBase gmTotal gmTrivialRep := by
  simp only [PrincipalBundle.associatedSections, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]
  intro c
  simp only [AlgebraTensorModule.map_tmul, AlgHom.toLinearMap_apply,
    MulSemiringAction.toAlgHom_apply, gmS_smul, Representation.trivial_apply]

/-- At a nontrivial grading: for the trivial `𝔾_m`-torsor over `𝔸¹` and the trivial
representation, `s ⊗ 1` lies in `Γ_P(ℚ)_1` and not in `Γ_P(ℚ)_0`. -/
theorem associatedSectionsDeg_gm_one :
    gmS ⊗ₜ[ℚ] (1 : ℚ) ∈ PrincipalBundle.associatedSectionsDeg gmBase gmTrivialRep gmGrading 1 ∧
    gmS ⊗ₜ[ℚ] (1 : ℚ) ∉ PrincipalBundle.associatedSectionsDeg gmBase gmTrivialRep gmGrading 0 := by
  have hs1 : gmS ∈ gmGrading 1 := by
    have h := AddMonoidAlgebra.single_mem_gradeBy (gmWeight : ℕ × ℤ → ℤ) ((1 : ℕ), (0 : ℤ)) (1 : ℚ)
    rwa [show gmWeight ((1 : ℕ), (0 : ℤ)) = 1 by simp [gmWeight]] at h
  refine ⟨Submodule.mem_inf.2 ⟨gmS_tmul_mem, ⟨⟨gmS, hs1⟩ ⊗ₜ[ℚ] (1 : ℚ), rfl⟩⟩, ?_⟩
  rintro h
  obtain ⟨y, hy⟩ := (Submodule.mem_inf.1 h).2
  have key : ∀ y : gmGrading 0 ⊗[ℚ] ℚ,
      TensorProduct.rid ℚ gmTotal (TensorProduct.map (gmGrading 0).subtype LinearMap.id y) ∈
        gmGrading 0 := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b q => simpa using (gmGrading 0).smul_mem q b.2
    | add y y' hy hy' => simpa using add_mem hy hy'
  have h0 := key y
  rw [hy, TensorProduct.rid_tmul, one_smul] at h0
  have hsupp : ((1 : ℕ), (0 : ℤ)) ∈ (gmS.coeff.support : Set (ℕ × ℤ)) := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]; simp [gmS, AddMonoidAlgebra.coeff_single]
  have := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).1 h0 hsupp
  simp [gmWeight] at this

/-- Non-instance: grading `P = 𝔸¹ × 𝔾_m` by the fibre weight alone, `s` (degree `1` in `A`) goes to
weight `0`, so the projection is not `ℂ*`-equivariant (`algebraMap_mem` fails at `n = 1`). -/
theorem not_isGradedEquivariant_fibreGrading :
    ¬ PrincipalBundle.IsGradedEquivariant GmPoints (AddMonoidAlgebra.grade ℚ : ℕ → _)
      gmFibreGrading := by
  intro h
  have h1 := h.algebraMap_mem 1 (AddMonoidAlgebra.single 1 1)
    (AddMonoidAlgebra.single_mem_grade 1 1)
  rw [gmAlgebraMap_single] at h1
  have hsupp : ((1 : ℕ), (0 : ℤ)) ∈
      ((AddMonoidAlgebra.single ((1 : ℕ), (0 : ℤ)) (1 : ℚ)).coeff.support : Set (ℕ × ℤ)) := by
    rw [Finset.mem_coe, Finsupp.mem_support_iff]; simp [AddMonoidAlgebra.coeff_single]
  have := (AddMonoidAlgebra.mem_gradeBy_iff _ _ _ _).1 h1 hsupp
  simp at this

/-- `Γ_P` of the `G`-map `2 : ℚ → ℚ` (trivial representations) is `id ⊗ 2` and sends `s ⊗ 1` to
`s ⊗ 2 ≠ 0`. -/
theorem associatedSectionsMap_two :
    (PrincipalBundle.associatedSectionsMap gmBase gmTotal
      (LinearMap.intertwiningMap_of_isIntertwiningMap gmTrivialRep gmTrivialRep (2 : ℚ →ₗ[ℚ] ℚ)
        fun _ _ => rfl) ⟨_, gmS_tmul_mem⟩ : gmTotal ⊗[ℚ] ℚ) =
      AlgebraTensorModule.map (LinearMap.id : gmTotal →ₗ[gmBase] gmTotal) (2 : ℚ →ₗ[ℚ] ℚ)
        (gmS ⊗ₜ[ℚ] (1 : ℚ)) ∧
    AlgebraTensorModule.map (LinearMap.id : gmTotal →ₗ[gmBase] gmTotal) (2 : ℚ →ₗ[ℚ] ℚ)
        (gmS ⊗ₜ[ℚ] (1 : ℚ)) =
      gmS ⊗ₜ[ℚ] (2 : ℚ) ∧
    gmS ⊗ₜ[ℚ] (2 : ℚ) ≠ 0 := by
  refine ⟨rfl, by simp, fun h => ?_⟩
  have := congrArg (TensorProduct.rid ℚ gmTotal) h
  rw [TensorProduct.rid_tmul, map_zero] at this
  have h2 := congrArg (fun b : gmTotal => b.coeff ((1 : ℕ), (0 : ℤ))) this
  simp at h2

variable {C : Type u₁} [Category.{v₁} C]

/-- For `Z = Loc(∂S)` (`π = id`), forgetting to `Loc(S)` is faithful: a morphism of ramified local
systems is determined by its underlying morphism of local systems on `S`. -/
theorem ramifiedLocalSystems_fst_faithful (G : C ⥤ GrpCat.{v}) {S T : Type w}
    [TopologicalSpace S] [TopologicalSpace T] (i : C(T, S)) (c : C) :
    (Comma.fst _ _ : RamifiedLocalSystems G i (bettiLocalSystems G T) (𝟙 _) c ⥤ _).Faithful where
  map_injective {x y} f g h := by
    have hx : ∀ X, IsIso (x.hom.app X) := fun X =>
      IsIso.of_groupoid (C := ActionCategory (G.obj c) PUnit.{v + 1}) (x.hom.app X)
    have : IsIso x.hom := NatIso.isIso_of_isIso_app _
    refine Comma.hom_ext _ _ h ?_
    have wf := f.w
    have wg := g.w
    have hl : f.left = g.left := h
    rw [hl] at wf
    exact (cancel_epi x.hom).1 (wf.symm.trans wg)

/-- The trivial `ℤ/2`-local system on a point, with the identity boundary datum, is a point of
`Loc(pt, pt, Loc(pt))`. -/
theorem ramifiedLocalSystems_point_nonempty :
    Nonempty (RamifiedLocalSystems constZTwo (ContinuousMap.id PUnit.{1})
      (bettiLocalSystems constZTwo PUnit.{1}) (𝟙 _) ⟨⟨⟩⟩) :=
  ⟨⟨(Functor.const _).obj (ActionCategory.objEquiv (Multiplicative (ZMod 2)) PUnit.{1} PUnit.unit),
    _, 𝟙 _⟩⟩

/-- The trivial `ℤ`-local system on a point, with boundary datum labelled by the generator
`1 ∈ ℤ`, as a point of `Loc_ℤ(pt, pt, Loc(pt))`. -/
def genPoint : RamifiedLocalSystems idGrp (ContinuousMap.id PUnit.{1})
    (bettiLocalSystems idGrp PUnit.{1}) (𝟙 _) (GrpCat.of (Multiplicative ℤ)) :=
  ⟨(Functor.const _).obj ptZ, (Functor.const _).obj ptZ,
    (Functor.const (FundamentalGroupoid PUnit.{1})).map
      (⟨Multiplicative.ofAdd 1, rfl⟩ : ptZ ⟶ ptZ)⟩

/-- The prestack moves the boundary datum along `f : ℤ → ℤ/2`: the transported point of
`Loc(pt, pt, Loc(pt))(ℤ/2)` has boundary label `f(1) = 1 ∈ ℤ/2` (not the identity `0`). -/
theorem ramifiedLocalSystemsPrestack_map_hom (x : FundamentalGroupoid PUnit.{1}) :
    @Eq (Multiplicative (ZMod 2)) ((((ramifiedLocalSystemsPrestack idGrp
      (ContinuousMap.id PUnit.{1}) (bettiLocalSystems idGrp PUnit.{1}) (𝟙 _)).map
        redTwo).toFunctor.obj genPoint).hom.app x).val (Multiplicative.ofAdd 1) :=
  rfl

/-- `a = 1 ∈ N⟦t⟧` moves the line `k e₁` of the fibre at `0` to `k (e₀ + e₁)`: the class of
`(∂ + p₋₁, [e₁])` is that of `(1 +ᵥ (∂ + p₋₁), [(1, 1)])`. -/
theorem miuraOperTwist_gauge_one :
    (Quot.mk _ (PoleOperForm.canonical 0 (0 : ℚ⟦X⟧),
      Projectivization.mk ℚ (Pi.single 1 1 : Fin 2 → ℚ) (by simp)) : MiuraOperTwist ℚ) =
      Quot.mk _ ((1 : ℚ⟦X⟧) +ᵥ PoleOperForm.canonical 0 (0 : ℚ⟦X⟧),
        Projectivization.mk ℚ (![1, 1] : Fin 2 → ℚ) (by simp)) := by
  apply Quot.sound
  refine ⟨1, rfl, ?_⟩
  rw [Projectivization.smul_mk]
  congr 1
  funext i
  erw [Matrix.SpecialLinearGroup.smul_def]
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- A gauge transformation vanishing at `0` does not move the line in the fibre at `0`. -/
theorem miuraOperTwist_gauge_vanishing (N : PoleOperForm ℚ 0) (ℓ : ℙ ℚ (Fin 2 → ℚ)) (a : ℚ⟦X⟧)
    (ha : PowerSeries.constantCoeff a = 0) :
    (Quot.mk _ (N, ℓ) : MiuraOperTwist ℚ) = Quot.mk _ (a +ᵥ N, ℓ) := by
  apply Quot.sound
  refine ⟨a, rfl, ?_⟩
  convert one_smul SL(2, ℚ) ℓ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha]

/-- Non-collapse: the fibre of `MOp → Op` over an oper `N` is `ℙ¹`, not a point; the Miura opers
`(N, [e₀])` and `(N, [e₁])` differ (every `(1, c; 0, 1)` fixes `[e₀]`). -/
theorem miuraOperTwist_fibre_ne (k : Type) [Field k] (N : PoleOperForm k 0) :
    (Quot.mk _ (N, lineE0 k) : MiuraOperTwist k) ≠ Quot.mk _ (N, lineE1 k) := by
  intro h
  let f : MiuraOperTwist k → Prop := Quot.lift (fun p => p.2 = lineE0 k) (by
    rintro p q ⟨a, -, h2⟩
    rw [← h2]
    exact propext (sl2_smul_eq_lineE0_iff _ rfl rfl _).symm)
  have h1 : f (Quot.mk _ (N, lineE0 k)) := rfl
  rw [h] at h1
  exact lineE1_ne_lineE0 k h1

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `MapsLie(k, 𝔤)(A) = A ⊗ 𝔤` (`k` the abelian line): evaluation at `1` is a bijection. -/
theorem mapsLie_line_bijective (𝔤 : Type) [LieRing 𝔤] [LieAlgebra ℚ 𝔤] (A : CommAlgCat.{0} ℚ) :
    Function.Bijective (fun φ : (Prestack.mapsLie ℚ ℚ 𝔤).obj A => φ 1) := by
  constructor
  · intro φ ψ h
    have hφ : ∀ c : ℚ, φ c = c • φ 1 := fun c => by
      have := φ.map_smul c 1
      rw [smul_eq_mul, mul_one] at this
      exact this
    have hψ : ∀ c : ℚ, ψ c = c • ψ 1 := fun c => by
      have := ψ.map_smul c 1
      rw [smul_eq_mul, mul_one] at this
      exact this
    exact LieHom.ext fun c => (hφ c).trans ((congrArg (c • ·) h).trans (hψ c).symm)
  · intro y
    refine ⟨{ LinearMap.toSpanSingleton ℚ _ y with map_lie' := ?_ }, one_smul ℚ y⟩
    intro a b
    simp [Ring.lie_def, mul_comm]

/-- `x ↦ 1 ⊗ x₀₀` is linear but not a point of `MapsLie(𝔤𝔩₂, k)(k)`: `⁅E₀₁, E₁₀⁆₀₀ = 1`. -/
theorem mapsLie_entry_not_mem :
    ¬ ∃ φ : (Prestack.mapsLie ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ).obj (CommAlgCat.of ℚ ℚ),
      ∀ x, φ x = (1 : ℚ) ⊗ₜ[ℚ] x 0 0 := by
  rintro ⟨φ, hφ⟩
  have h := φ.map_lie (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  rw [hφ, hφ, hφ] at h
  have h' := congrArg (TensorProduct.lid ℚ ℚ) h
  simp [Ring.lie_def] at h'

end AlgebraicGeometry.RamifiedSanity
