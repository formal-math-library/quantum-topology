import Canon.AlgebraicGeometry.Hitchin.Cameral
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Flat.Stability
import Mathlib.RingTheory.RingHom.Flat
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Data.Complex.Basic

noncomputable section

open CategoryTheory Limits Polynomial AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Hitchin.Cameral

variable (R : Type) [CommRing R]

/-- `t/S₃ = 𝔸³` over `R`, with coordinates the coefficients `a₀, a₁, a₂`. -/
abbrev A : Type := MvPolynomial (Fin 3) R

/-- The characteristic polynomial `T³ - a₀T² + a₁T - a₂`. -/
def charPoly : (A R)[X] :=
  X ^ 3 - C (MvPolynomial.X 0) * X ^ 2 + C (MvPolynomial.X 1) * X - C (MvPolynomial.X 2)

lemma charPoly_monic : (charPoly R).Monic := by
  unfold charPoly; monicity!

/-- `t/S₂ = A[T]/(f)`: the spectral (characteristic-polynomial) cover of `t/S₃`. -/
abbrev B₁ : Type := AdjoinRoot (charPoly R)

/-- The coordinate `aᵢ` of `t/S₃`, seen in an `A`-algebra. -/
abbrev coeff (S : Type) [CommRing S] [Algebra (A R) S] (i : Fin 3) : S :=
  algebraMap (A R) S (MvPolynomial.X i)

/-- The quadratic `f / (T - x₀) = T² + (x₀ - a₀)T + (a₁ - a₀x₀ + x₀²)` over `B₁`. -/
def quad : (B₁ R)[X] :=
  X ^ 2 + C (AdjoinRoot.root (charPoly R) - coeff R (B₁ R) 0) * X +
    C (coeff R (B₁ R) 1 - coeff R (B₁ R) 0 * AdjoinRoot.root (charPoly R) +
      AdjoinRoot.root (charPoly R) ^ 2)

lemma quad_monic : (quad R).Monic := by
  unfold quad; monicity!

/-- `t = 𝔸³ = B₁[T]/(q)`: the splitting algebra of the characteristic polynomial. -/
abbrev B₂ : Type := AdjoinRoot (quad R)

instance : Module.Finite (B₁ R) (B₂ R) := (quad_monic R).finite_adjoinRoot
instance : Module.Free (B₁ R) (B₂ R) := (quad_monic R).free_adjoinRoot
instance : Module.Finite (A R) (B₁ R) := (charPoly_monic R).finite_adjoinRoot
instance : Module.Free (A R) (B₁ R) := (charPoly_monic R).free_adjoinRoot

instance : Module.Finite (A R) (B₂ R) := Module.Finite.trans (B₁ R) (B₂ R)
instance : Module.Flat (A R) (B₂ R) := Module.Flat.trans (A R) (B₁ R) (B₂ R)

/-- The three roots `x₀, x₁, x₂ = a₀ - x₀ - x₁` in `B₂`. -/
def x : Fin 3 → B₂ R :=
  ![algebraMap (B₁ R) (B₂ R) (AdjoinRoot.root (charPoly R)), AdjoinRoot.root (quad R),
    coeff R (B₂ R) 0 - algebraMap (B₁ R) (B₂ R) (AdjoinRoot.root (charPoly R)) -
      AdjoinRoot.root (quad R)]

lemma coeff_B₂ (i : Fin 3) :
    coeff R (B₂ R) i = algebraMap (B₁ R) (B₂ R) (coeff R (B₁ R) i) :=
  IsScalarTower.algebraMap_apply _ _ _ _

lemma eval₂_charPoly {S : Type} [CommRing S] (g : A R →+* S) (t : S) :
    (charPoly R).eval₂ g t = t ^ 3 - g (MvPolynomial.X 0) * t ^ 2 + g (MvPolynomial.X 1) * t -
      g (MvPolynomial.X 2) := by
  simp [charPoly]

lemma eval₂_quad {S : Type} [CommRing S] (g : B₁ R →+* S) (t : S) :
    (quad R).eval₂ g t = t ^ 2 + (g (AdjoinRoot.root (charPoly R)) - g (coeff R (B₁ R) 0)) * t +
      (g (coeff R (B₁ R) 1) - g (coeff R (B₁ R) 0) * g (AdjoinRoot.root (charPoly R)) +
        g (AdjoinRoot.root (charPoly R)) ^ 2) := by
  simp [quad, eval₂_pow]

lemma cubic_x0 : x R 0 ^ 3 - coeff R (B₂ R) 0 * x R 0 ^ 2 + coeff R (B₂ R) 1 * x R 0 -
    coeff R (B₂ R) 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (charPoly R)
  rw [eval₂_charPoly] at h
  have h' := congrArg (algebraMap (B₁ R) (B₂ R)) h
  simp only [map_sub, map_add, map_mul, map_pow, map_zero] at h'
  simp only [x, Matrix.cons_val_zero, coeff_B₂]
  rw [← h']
  simp [coeff, AdjoinRoot.algebraMap_eq]

lemma quad_x1 : x R 1 ^ 2 + (x R 0 - coeff R (B₂ R) 0) * x R 1 +
    (coeff R (B₂ R) 1 - coeff R (B₂ R) 0 * x R 0 + x R 0 ^ 2) = 0 := by
  have h := AdjoinRoot.eval₂_root (quad R)
  rw [eval₂_quad] at h
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, coeff_B₂]
  rw [← h]
  simp [coeff, AdjoinRoot.algebraMap_eq]

lemma e₁ : x R 0 + x R 1 + x R 2 = coeff R (B₂ R) 0 := by
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  ring

lemma e₂ : x R 0 * x R 1 + x R 0 * x R 2 + x R 1 * x R 2 = coeff R (B₂ R) 1 := by
  have h := quad_x1 R
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h ⊢
  linear_combination -h

lemma e₃ : x R 0 * x R 1 * x R 2 = coeff R (B₂ R) 2 := by
  have h := quad_x1 R
  have hf := cubic_x0 R
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at h hf ⊢
  linear_combination -(algebraMap (B₁ R) (B₂ R) (AdjoinRoot.root (charPoly R))) * h + hf

/-- Every `xᵢ` is a root of the characteristic polynomial. -/
lemma cubic_x (i : Fin 3) : x R i ^ 3 - coeff R (B₂ R) 0 * x R i ^ 2 +
    coeff R (B₂ R) 1 * x R i - coeff R (B₂ R) 2 = 0 := by
  have key : ∀ t : B₂ R, t ^ 3 - coeff R (B₂ R) 0 * t ^ 2 + coeff R (B₂ R) 1 * t -
      coeff R (B₂ R) 2 = (t - x R 0) * (t - x R 1) * (t - x R 2) := fun t => by
    linear_combination t ^ 2 * e₁ R - t * e₂ R + e₃ R
  rw [key]
  fin_cases i <;> simp

/-- For `i ≠ j`, `xⱼ` is a root of `f / (T - xᵢ)`. -/
lemma quad_x {i j : Fin 3} (hij : i ≠ j) : x R j ^ 2 + (x R i - coeff R (B₂ R) 0) * x R j +
    (coeff R (B₂ R) 1 - coeff R (B₂ R) 0 * x R i + x R i ^ 2) = 0 := by
  have h1 := e₁ R
  have h2 := e₂ R
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
    first
    | linear_combination (x R 0 + x R 1) * h1 - h2
    | linear_combination (x R 0 + x R 2) * h1 - h2
    | linear_combination (x R 1 + x R 2) * h1 - h2

lemma x_two : x R 2 = coeff R (B₂ R) 0 - x R 0 - x R 1 := rfl

variable {R}

/-- `σ ∈ S₃` on `B₁ → B₂`: `x₀ ↦ x_{σ 0}`. -/
def act₁ (σ : Equiv.Perm (Fin 3)) : B₁ R →ₐ[A R] B₂ R :=
  AdjoinRoot.liftAlgHom (charPoly R) (Algebra.ofId (A R) (B₂ R)) (x R (σ 0)) (by
    rw [eval₂_charPoly]
    simpa [Algebra.ofId_apply] using cubic_x R (σ 0))

lemma act₁_root (σ : Equiv.Perm (Fin 3)) : act₁ σ (AdjoinRoot.root (charPoly R)) = x R (σ 0) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

lemma act₁_coeff (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    act₁ σ (coeff R (B₁ R) i) = coeff R (B₂ R) i :=
  (act₁ σ).commutes _

/-- `σ ∈ S₃` on `B₂ = R[x₀, x₁, x₂]`: `xᵢ ↦ x_{σ i}`. -/
def act (σ : Equiv.Perm (Fin 3)) : B₂ R →ₐ[A R] B₂ R :=
  AdjoinRoot.liftAlgHom (quad R) (act₁ σ) (x R (σ 1)) (by
    rw [eval₂_quad]
    simp only [AlgHom.coe_toRingHom, act₁_root, act₁_coeff]
    exact quad_x R (σ.injective.ne (by decide)))

lemma act_coeff (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    act σ (coeff R (B₂ R) i) = coeff R (B₂ R) i :=
  (act σ).commutes _

lemma act_x (σ : Equiv.Perm (Fin 3)) (i : Fin 3) : act σ (x R i) = x R (σ i) := by
  have h0 : act σ (x R 0) = x R (σ 0) := by
    simp only [x, Matrix.cons_val_zero, AdjoinRoot.algebraMap_eq]
    rw [act, AdjoinRoot.liftAlgHom_of]
    exact act₁_root σ
  have h1 : act σ (x R 1) = x R (σ 1) := by
    simp only [x, Matrix.cons_val_one, Matrix.cons_val_zero]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _
  have hsum : x R (σ 0) + x R (σ 1) + x R (σ 2) = coeff R (B₂ R) 0 := by
    have := Equiv.sum_comp σ (x R)
    simp only [Fin.sum_univ_three] at this
    rw [this, e₁]
  fin_cases i
  · exact h0
  · exact h1
  · show act σ (x R 2) = x R (σ 2)
    rw [x_two, map_sub, map_sub, act_coeff, h0, h1]
    linear_combination -hsum

/-- An `A`-algebra endomorphism of `B₂` is determined by the images of `x₀` and `x₁`. -/
lemma algHom_ext {φ ψ : B₂ R →ₐ[A R] B₂ R} (h0 : φ (x R 0) = ψ (x R 0))
    (h1 : φ (x R 1) = ψ (x R 1)) : φ = ψ := by
  apply AdjoinRoot.algHom_ext'
  · apply AdjoinRoot.algHom_ext'
    · exact Subsingleton.elim _ _
    · simpa [x, AdjoinRoot.algebraMap_eq] using h0
  · simpa [x] using h1

lemma act_mul (σ τ : Equiv.Perm (Fin 3)) :
    act (R := R) (σ * τ) = (act σ).comp (act τ) :=
  algHom_ext (by simp [act_x]) (by simp [act_x])

lemma act_one : act (R := R) (1 : Equiv.Perm (Fin 3)) = AlgHom.id (A R) (B₂ R) :=
  algHom_ext (by simp [act_x]) (by simp [act_x])

variable (R)

/-- `tot(L ⊗ t) = Spec B₂` over `tot(L ⊗ t)/W = Spec A`. -/
def coverV : Over (Spec (CommRingCat.of (A R))) :=
  Over.mk (Spec.map (CommRingCat.ofHom (algebraMap (A R) (B₂ R))))

variable {R}

/-- The automorphism of `Spec B₂` over `Spec A` induced by an `A`-algebra map. -/
def specAct (φ : B₂ R →ₐ[A R] B₂ R) : coverV R ⟶ coverV R :=
  Over.homMk (Spec.map (CommRingCat.ofHom φ.toRingHom)) (by
    simp only [coverV, Over.mk_hom]
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    exact φ.comp_algebraMap)

lemma specAct_comp (φ ψ : B₂ R →ₐ[A R] B₂ R) :
    specAct (φ.comp ψ) = specAct φ ≫ specAct ψ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (φ.comp ψ).toRingHom) =
    Spec.map (CommRingCat.ofHom φ.toRingHom) ≫ Spec.map (CommRingCat.ofHom ψ.toRingHom)
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  rfl

lemma specAct_id : specAct (AlgHom.id (A R) (B₂ R)) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  change Spec.map (CommRingCat.ofHom (RingHom.id (B₂ R))) = 𝟙 (Spec (CommRingCat.of (B₂ R)))
  rw [CommRingCat.ofHom_id, Spec.map_id]

variable (R)

/-- `S₃` acting on `Spec B₂` over `Spec A`, `σ` acting through `act σ⁻¹` (`Spec` reverses
composition). -/
def ρ : Equiv.Perm (Fin 3) →* End (coverV R) where
  toFun σ := specAct (act σ⁻¹)
  map_one' := by rw [inv_one, act_one, specAct_id]; rfl
  map_mul' σ τ := by rw [End.mul_def, mul_inv_rev, act_mul, specAct_comp]

/-- The `S₃`-scheme `tot(L ⊗ t) = Spec R[x₀, x₁, x₂]` over `tot(L ⊗ t)/W = Spec A`. -/
def cover : Action (Over (Spec (CommRingCat.of (A R)))) (Equiv.Perm (Fin 3)) :=
  ⟨coverV R, ρ R⟩

lemma act_comp_algebraMap {σ : Equiv.Perm (Fin 3)} (hσ : σ 0 = 0) :
    (act (R := R) σ).toRingHom.comp (algebraMap (B₁ R) (B₂ R)) = algebraMap (B₁ R) (B₂ R) := by
  have : (act σ).comp (IsScalarTower.toAlgHom (A R) (B₁ R) (B₂ R)) =
      IsScalarTower.toAlgHom (A R) (B₁ R) (B₂ R) := by
    apply AdjoinRoot.algHom_ext'
    · exact Subsingleton.elim _ _
    · have h := act_x (R := R) σ 0
      rw [hσ] at h
      simpa [x] using h
  exact congrArg AlgHom.toRingHom this

/-- The point `a = (3, 2, 0)` of `t/S₃` and the ordering `(0, 1, 2)` of the roots of
`T³ - 3T² + 2T`: a ring map `B₂ → R` with `x₀ ↦ 0` and `x₁ ↦ 1`. -/
def evalPoint : B₂ R →+* R :=
  AdjoinRoot.lift
    (AdjoinRoot.lift (MvPolynomial.eval ![3, 2, 0]) 0 (by rw [eval₂_charPoly]; simp))
    1 (by rw [eval₂_quad]; simp [coeff, AdjoinRoot.algebraMap_eq]; norm_num)

lemma evalPoint_x0 : evalPoint R (x R 0) = 0 := by
  simp [evalPoint, x, AdjoinRoot.algebraMap_eq]

lemma evalPoint_x1 : evalPoint R (x R 1) = 1 := by
  simp [evalPoint, x]

/-- The transposition `(0 1)` acts non-trivially on `B₂`: the `S₃`-action is not the trivial
one. -/
theorem act_swap_ne_id [Nontrivial R] :
    act (R := R) (Equiv.swap 0 1) ≠ AlgHom.id (A R) (B₂ R) := by
  intro h
  have h' := congrArg (fun φ : B₂ R →ₐ[A R] B₂ R => evalPoint R (φ (x R 0))) h
  simp only [act_x, Equiv.swap_apply_left, AlgHom.id_apply, evalPoint_x0, evalPoint_x1] at h'
  exact one_ne_zero h'

end RT.Witnesses.AlgebraicGeometry.Hitchin.Cameral
