import Canon.Algebra.Homology.MatrixFactorization.Essential
import Canon.Algebra.Homology.MatrixFactorization.Essential.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MvPolynomial.Basic

universe u

open CategoryTheory

noncomputable section

namespace QT.Witnesses.Algebra.Homology.MatrixFactorization.Essential

open _root_.MatrixFactorization _root_.MatrixFactorization.EssentialSanity

section Idempotent

variable {R : Type u} [CommRing R]

/-- An idempotent of a ring without zero divisors is `0` or `1`. -/
theorem eq_zero_or_one_of_mul_self [NoZeroDivisors R] {e : R} (h : e * e = e) :
    e = 0 ∨ e = 1 := by
  have h' : e * (e - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.mp h' with h₀ | h₁
  · exact Or.inl h₀
  · exact Or.inr (sub_eq_zero.mp h₁)

/-- If `α : R → P` has a section `β` (`α ∘ β = id`), then `P = 0` or `β (α 1) = 1`;
`β (α 1)` is an idempotent of `R`. -/
theorem forall_eq_zero_or_eq_one [NoZeroDivisors R] {P : Type*} [AddCommGroup P] [Module R P]
    (α : R →ₗ[R] P) (β : P →ₗ[R] R) (hαβ : ∀ p, α (β p) = p) :
    (∀ p : P, p = 0) ∨ β (α 1) = 1 := by
  have hid : β (α 1) * β (α 1) = β (α 1) := by
    calc β (α 1) * β (α 1) = β (α 1) • β (α 1) := (smul_eq_mul _ _).symm
      _ = β (α (β (α 1) • (1 : R))) := by rw [map_smul, map_smul]
      _ = β (α (β (α 1))) := by rw [smul_eq_mul, mul_one]
      _ = β (α 1) := by rw [hαβ]
  rcases eq_zero_or_one_of_mul_self hid with h0 | h1
  · left
    intro p
    have e1 : β (α (β p)) = β p * β (α 1) := by
      rw [← smul_eq_mul, ← map_smul, ← map_smul, smul_eq_mul, mul_one]
    rw [hαβ, h0, mul_zero] at e1
    calc p = α (β p) := (hαβ p).symm
      _ = α 0 := by rw [e1]
      _ = 0 := map_zero α
  · exact Or.inr h1

end Idempotent

section Summand

variable {R : Type u} [CommRing R] {w : R}
variable {L A B : _root_.MatrixFactorization.{u} R w}

/-- `fst ∘ φ.hom` in degree zero. -/
def proj₀ (φ : L ≅ directSum A B) : L.obj.X₀ →ₗ[R] A.obj.X₀ :=
  LinearMap.fst R A.obj.X₀ B.obj.X₀ ∘ₗ φ.hom.hom.f₀

/-- `fst ∘ φ.hom` in degree one. -/
def proj₁ (φ : L ≅ directSum A B) : L.obj.X₁ →ₗ[R] A.obj.X₁ :=
  LinearMap.fst R A.obj.X₁ B.obj.X₁ ∘ₗ φ.hom.hom.f₁

/-- `φ.inv ∘ inl` in degree zero. -/
def incl₀ (φ : L ≅ directSum A B) : A.obj.X₀ →ₗ[R] L.obj.X₀ :=
  φ.inv.hom.f₀ ∘ₗ LinearMap.inl R A.obj.X₀ B.obj.X₀

/-- `φ.inv ∘ inl` in degree one. -/
def incl₁ (φ : L ≅ directSum A B) : A.obj.X₁ →ₗ[R] L.obj.X₁ :=
  φ.inv.hom.f₁ ∘ₗ LinearMap.inl R A.obj.X₁ B.obj.X₁

/-- `proj₀ ∘ incl₀ = id` (`fst ∘ φ.hom ∘ φ.inv ∘ inl = fst ∘ inl`). -/
theorem proj₀_incl₀ (φ : L ≅ directSum A B) (a : A.obj.X₀) : proj₀ φ (incl₀ φ a) = a :=
  congrArg Prod.fst (inv_hom_f₀ φ ((a, 0) : A.obj.X₀ × B.obj.X₀))

/-- `proj₀` intertwines the differentials: `d_A (proj₀ r) = proj₁ (d_L r)`. -/
theorem d₀_proj₀ (φ : L ≅ directSum A B) (r : L.obj.X₀) :
    A.obj.d₀ (proj₀ φ r) = proj₁ φ (L.obj.d₀ r) :=
  (congrArg Prod.fst (LinearMap.congr_fun φ.hom.hom.comm₀ r)).symm

/-- `incl₀` intertwines the differentials: `incl₀ (d_A v) = d_L (incl₁ v)`. -/
theorem incl₀_d₁ (φ : L ≅ directSum A B) (v : A.obj.X₁) :
    incl₀ φ (A.obj.d₁ v) = L.obj.d₁ (incl₁ φ v) := by
  have e : ((A.obj.d₁ v, 0) : A.obj.X₀ × B.obj.X₀) =
      (directSum A B).obj.d₁ ((v, 0) : A.obj.X₁ × B.obj.X₁) :=
    Prod.ext rfl (map_zero B.obj.d₁).symm
  exact (congrArg φ.inv.hom.f₀ e).trans
    (LinearMap.congr_fun φ.inv.hom.comm₁ ((v, 0) : A.obj.X₁ × B.obj.X₁))

/-- A contractible factorization with `A⁰ = 0` has `A¹ = 0` (`b = h d b + d h b = 0`). -/
theorem subsingleton_X₁_of_isContractible (hA : IsContractible A) [Subsingleton A.obj.X₀] :
    Subsingleton A.obj.X₁ := by
  obtain ⟨k⟩ := hA
  have hb : ∀ c : A.obj.X₁, c = 0 := fun c => by
    have e := LinearMap.congr_fun k.eq₁ c
    change c - 0 = k.h₀ (A.obj.d₁ c) + A.obj.d₀ (k.h₁ c) at e
    rw [Subsingleton.elim (A.obj.d₁ c) 0, Subsingleton.elim (k.h₁ c) 0, map_zero, map_zero,
      add_zero, sub_zero] at e
    exact e
  exact ⟨fun b b' => (hb b).trans (hb b').symm⟩

end Summand

section RankOne

variable {R : Type u} [CommRing R] {w : R}

/-- The rank-one factorization `R --x--> R --y--> R` of `w = x y` over a ring without zero
divisors has no contractible summand as soon as `1 ∉ (x, y)` (Khovanov–Rozansky p. 24–25: the
rank-one factorization is nontrivial when `a₀, a₁ ∈ m`). Given `{x, y} ≅ A ⊕ B` with `A`
contractible, the idempotent `e = incl₀ (proj₀ 1)` of `R` is `0` — then `A⁰ = 0` and `A¹ = 0` by
the contracting homotopy — or `1`, which transports the homotopy to `1 = x c₁ + y c₀`. -/
theorem hasNoContractibleSummand_rankOne [NoZeroDivisors R] (x y : R) (h : x * y = w)
    (hxy : ∀ a b : R, x * a + y * b ≠ 1) : HasNoContractibleSummand (rankOne x y h) := by
  rintro A B ⟨φ⟩ hA
  rcases forall_eq_zero_or_eq_one (proj₀ φ) (incl₀ φ) (proj₀_incl₀ φ) with hz | he
  · have : Subsingleton A.obj.X₀ := ⟨fun p q => (hz p).trans (hz q).symm⟩
    exact ⟨this, subsingleton_X₁_of_isContractible hA⟩
  · exfalso
    obtain ⟨k⟩ := hA
    have e1 := LinearMap.congr_fun k.eq₀ (proj₀ φ (1 : R))
    change proj₀ φ (1 : R) - 0 =
      k.h₁ (A.obj.d₀ (proj₀ φ (1 : R))) + A.obj.d₁ (k.h₀ (proj₀ φ (1 : R))) at e1
    rw [sub_zero] at e1
    have e2 := congrArg (incl₀ φ) e1
    rw [he, map_add, d₀_proj₀, incl₀_d₁] at e2
    have e3 : proj₁ φ ((rankOne x y h).obj.d₀ (1 : R)) = x • proj₁ φ (1 : R) :=
      map_smul (proj₁ φ) x (1 : R)
    rw [e3, map_smul, map_smul] at e2
    have e4 : (1 : R) = x * (incl₀ φ (k.h₁ (proj₁ φ (1 : R))) : R) +
        y * (incl₁ φ (k.h₀ (proj₀ φ (1 : R))) : R) := e2
    exact hxy _ _ e4.symm

end RankOne

section Swap

variable {R : Type u} [CommRing R] {w : R}

/-- The swap isomorphism `M ⊕ N ≅ N ⊕ M` of factorizations, `(m, n) ↦ (n, m)`. -/
def swapIso (M N : _root_.MatrixFactorization.{u} R w) : directSum M N ≅ directSum N M :=
  ObjectProperty.isoMk _
    { hom := ⟨(LinearMap.snd R M.obj.X₀ N.obj.X₀).prod (LinearMap.fst R M.obj.X₀ N.obj.X₀),
        (LinearMap.snd R M.obj.X₁ N.obj.X₁).prod (LinearMap.fst R M.obj.X₁ N.obj.X₁),
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      inv := ⟨(LinearMap.snd R N.obj.X₀ M.obj.X₀).prod (LinearMap.fst R N.obj.X₀ M.obj.X₀),
        (LinearMap.snd R N.obj.X₁ M.obj.X₁).prod (LinearMap.fst R N.obj.X₁ M.obj.X₁),
        LinearMap.ext fun _ => rfl, LinearMap.ext fun _ => rfl⟩
      hom_inv_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl)
      inv_hom_id := Duplex.Hom.ext (LinearMap.ext fun _ => rfl) (LinearMap.ext fun _ => rfl) }

end Swap

section Model

open MvPolynomial

/-- The potential `w = x y` in `R = ℚ[x, y]`. -/
def xyPotential : MvPolynomial (Fin 2) ℚ := X 0 * X 1

/-- The Koszul factorization `{x, y}`: `R --x--> R --y--> R` over `R = ℚ[x, y]`, `w = x y`
(Khovanov–Rozansky p. 14; the nontrivial rank-one factorization of the Example on p. 24). -/
def koszulXY : _root_.MatrixFactorization.{0} (MvPolynomial (Fin 2) ℚ) xyPotential :=
  rankOne (X 0) (X 1) rfl

/-- `1 ∉ (x, y)` in `ℚ[x, y]`: the constant coefficient of `x a + y b` is `0`. -/
theorem x_mul_add_y_mul_ne_one (a b : MvPolynomial (Fin 2) ℚ) : X 0 * a + X 1 * b ≠ 1 :=
  fun e => by simpa using congrArg constantCoeff e

/-- `{x, y}` has no contractible summand. -/
theorem hasNoContractibleSummand_koszulXY : HasNoContractibleSummand koszulXY :=
  hasNoContractibleSummand_rankOne (X 0) (X 1) rfl x_mul_add_y_mul_ne_one

/-- `M = {x, y} ⊕ {1, xy}` over `ℚ[x, y]`: a rank-two factorization of `w = x y` with a
contractible summand `{1, xy} = R --1--> R --xy--> R` (factorization (6), p. 23) and the
essential summand `{x, y}`. -/
def koszulXYPlusTrivial : _root_.MatrixFactorization.{0} (MvPolynomial (Fin 2) ℚ) xyPotential :=
  directSum koszulXY (trivialOne (MvPolynomial (Fin 2) ℚ) xyPotential)

/-- Model: the essential decomposition `M ≅ M_es ⊕ M_c` of `M = {x, y} ⊕ {1, xy}` over
`ℚ[x, y]`, `w = xy`: `M_es = {x, y}` (no contractible summand), `M_c = {1, xy}` (contractible),
the isomorphism the identity of the direct sum. Khovanov–Rozansky, Matrix factorizations and link
homology I, §3, Corollary 3 and the Example of p. 24 (pdf pp. 24–25). -/
def koszulXYEssentialDecomp : EssentialDecomposition koszulXYPlusTrivial where
  essentialSummand := koszulXY
  contractibleSummand := trivialOne (MvPolynomial (Fin 2) ℚ) xyPotential
  iso := Iso.refl _
  hasNoContractibleSummand := hasNoContractibleSummand_koszulXY
  isContractible := isContractible_trivialOne _ _

/-- Check: the essential summand of the model is `{x, y}`, whose `d₀` is multiplication by `x`. -/
theorem koszulXYEssentialDecomp_d₀ (a : MvPolynomial (Fin 2) ℚ) :
    koszulXYEssentialDecomp.essentialSummand.obj.d₀ a = X 0 * a := rfl

/-- Check: `M` itself has a contractible summand (`{1, xy}`, nonzero), so `M_es ≠ M`:
`HasNoContractibleSummand M` fails. -/
theorem not_hasNoContractibleSummand_koszulXYPlusTrivial :
    ¬ HasNoContractibleSummand koszulXYPlusTrivial := fun hN => by
  obtain ⟨hs, -⟩ := hN _ _ ⟨swapIso koszulXY (trivialOne _ xyPotential)⟩
    (isContractible_trivialOne _ _)
  exact one_ne_zero (@Subsingleton.elim (MvPolynomial (Fin 2) ℚ) hs 1 0)

end Model

end QT.Witnesses.Algebra.Homology.MatrixFactorization.Essential

end
