import Canon.RingTheory.MvPowerSeries.MultiIndex
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.Grp
import Mathlib.CategoryTheory.Monoidal.Mod
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.RingTheory.FormalGroup.Basic
import Mathlib.RingTheory.MvPowerSeries.Substitution

noncomputable section

open MvPowerSeries

namespace FormalGroup

variable (R : Type*) [CommSemiring R]

/-- Lazard's `n`th homogeneous symmetric 2-cocycle
`C_n(X, Y) = (1/d)[(X + Y)^n - X^n - Y^n] = ∑_{0<i<n} ((n choose i)/d) X^i Y^{n-i}`, where
`d = p` if `n` is a power of the prime `p` and `d = 1` otherwise. It has integer coefficients
(`d` divides each `n choose i`, `0 < i < n`), and this is its image over `R`. It is `0` for
`n ≤ 1`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, Remark 2.8,
unnumbered formula.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 62-63, prose.
See more: Hazewinkel, Formal Groups and Applications, (1.6.5).
Catalogue: ht-def-symmetric-2-cocycle-lazard. -/
def lazardCocycle (n : ℕ) : MvPolynomial (Fin 2) R :=
  ∑ i ∈ Finset.Ioo 0 n, MvPolynomial.C ((n.choose i / n.primePowerBase : ℕ) : R) *
    MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (n - i)

end FormalGroup

/-- A formal group chunk of order `m` over `R`: a polynomial
`F_m(X, Y)` of total degree `≤ m`, with `F_m = X + Y + (terms of degree ≥ 2)`, such that
`F_m(F_m(X, Y), Z) ≡ F_m(X, F_m(Y, Z))` modulo degree `m + 1` and `F_m(X, Y) = F_m(Y, X)`.
See more: Hazewinkel, Formal Groups and Applications, §1.6, unnumbered.
Catalogue: ht-def-formal-group-law-chunk. -/
structure FormalGroupChunk (R : Type*) [CommRing R] (m : ℕ) where
  /-- The polynomial `F_m(X, Y)`. -/
  toPolynomial : MvPolynomial (Fin 2) R
  /-- `F_m` has total degree at most `m`. -/
  totalDegree_le : toPolynomial.totalDegree ≤ m
  /-- `F_m` has no constant term. -/
  zero_constantCoeff : MvPolynomial.constantCoeff toPolynomial = 0
  /-- The coefficient of `X` is `1`. -/
  lin_coeff_X : toPolynomial.coeff (Finsupp.single 0 1) = 1
  /-- The coefficient of `Y` is `1`. -/
  lin_coeff_Y : toPolynomial.coeff (Finsupp.single 1 1) = 1
  /-- Associativity modulo degree `m + 1`. -/
  assoc : ModEqDegree (m + 1)
    ((toPolynomial : MvPowerSeries (Fin 2) R).subst
      ![(toPolynomial : MvPowerSeries (Fin 2) R).subst
        ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2])
    ((toPolynomial : MvPowerSeries (Fin 2) R).subst
      ![(X 0 : MvPowerSeries (Fin 3) R), (toPolynomial : MvPowerSeries (Fin 2) R).subst
        ![(X 1 : MvPowerSeries (Fin 3) R), X 2]])
  /-- Commutativity `F_m(X, Y) = F_m(Y, X)`. -/
  comm : (toPolynomial : MvPowerSeries (Fin 2) R).subst ![(X 1 : MvPowerSeries (Fin 2) R), X 0] =
    toPolynomial

namespace FormalGroup

variable {R : Type*} [CommRing R]

/-- The truncation `F^{[m]}(X, Y)` of a commutative formal group law `F(X, Y)` to a chunk of order
`m ≥ 1`: the coefficients `a_{ij}` of `F` with `i + j > m` are set to `0`.
See more: Hazewinkel, Formal Groups and Applications, Example (5.7.2).
Catalogue: ht-con-truncation-f-m-x-y-of-a-formal-group-law-to-a-chunk. -/
def toChunk (F : FormalGroup R) [F.IsComm] (m : ℕ) (hm : m ≠ 0) : FormalGroupChunk R m where
  toPolynomial := truncTotal (m + 1) F.toPowerSeries
  totalDegree_le := by
    have := totalDegree_truncTotal_lt F.toPowerSeries (by omega : m + 1 ≠ 0)
    omega
  zero_constantCoeff := by
    rw [constantCoeff_truncTotal_eq_ite, if_pos m.succ_pos, F.zero_constantCoeff]
  lin_coeff_X := by
    rw [coeff_truncTotal _
      (by simp only [Fin.isValue, Finsupp.degree_single, lt_add_iff_pos_left]; omega),
      F.lin_coeff_X]
  lin_coeff_Y := by
    rw [coeff_truncTotal _
      (by simp only [Fin.isValue, Finsupp.degree_single, lt_add_iff_pos_left]; omega),
      F.lin_coeff_Y]
  assoc := by
    set T := truncTotal (m + 1) F.toPowerSeries
    have key : ∀ {τ : Type} [Finite τ] (f g : MvPowerSeries (Fin 2) R)
        (a b : Fin 2 → MvPowerSeries τ R), (∀ i, (a i).constantCoeff = 0) →
        (∀ i, (b i).constantCoeff = 0) → truncTotal (m + 1) f = truncTotal (m + 1) g →
        (∀ i, truncTotal (m + 1) (a i) = truncTotal (m + 1) (b i)) →
        truncTotal (m + 1) (f.subst a) = truncTotal (m + 1) (g.subst b) := by
      intro τ _ f g a b ha hb hfg hab
      rw [truncTotal_subst ha, truncTotal_subst hb, hfg]
      simp_rw [hab]
    have hPF : truncTotal (m + 1) (T : MvPowerSeries (Fin 2) R) =
        truncTotal (m + 1) F.toPowerSeries :=
      (truncTotal_coe_eq_self_iff T m.succ_ne_zero).mpr (totalDegree_truncTotal_lt _ m.succ_ne_zero)
    have hT0 : (T : MvPowerSeries (Fin 2) R).constantCoeff = 0 := by
      rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe,
        ← MvPolynomial.constantCoeff_eq, constantCoeff_truncTotal_eq_ite, if_pos m.succ_pos,
        F.zero_constantCoeff]
    have hsub : ∀ (f : MvPowerSeries (Fin 2) R) (a : Fin 2 → MvPowerSeries (Fin 3) R),
        f.constantCoeff = 0 → (∀ i, (a i).constantCoeff = 0) → (f.subst a).constantCoeff = 0 :=
      fun f a hf ha => constantCoeff_subst_eq_zero (hasSubst_of_constantCoeff_zero ha) ha hf
    have hX : ∀ i j : Fin 3, ∀ k : Fin 2,
        (![(X i : MvPowerSeries (Fin 3) R), X j] k).constantCoeff = 0 := by
      intro i j k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, constantCoeff_X]
    have hu : ∀ i j : Fin 3, truncTotal (m + 1) ((T : MvPowerSeries (Fin 2) R).subst
        ![(X i : MvPowerSeries (Fin 3) R), X j]) =
        truncTotal (m + 1) (F.toPowerSeries.subst ![(X i : MvPowerSeries (Fin 3) R), X j]) :=
      fun i j => key _ _ ![X i, X j] ![X i, X j] (hX i j) (hX i j) hPF (fun _ => rfl)
    have hL := key (T : MvPowerSeries (Fin 2) R) F.toPowerSeries
      ![(T : MvPowerSeries (Fin 2) R).subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2]
      ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2]
      (Fin.forall_fin_two.mpr ⟨hsub _ _ hT0 (hX 0 1), by
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, constantCoeff_X]⟩)
      (Fin.forall_fin_two.mpr ⟨hsub _ _ F.zero_constantCoeff (hX 0 1), by
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, constantCoeff_X]⟩) hPF
      (Fin.forall_fin_two.mpr ⟨hu 0 1, by
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Matrix.cons_val_one,
          Matrix.cons_val_fin_one]⟩)
    have hR := key (T : MvPowerSeries (Fin 2) R) F.toPowerSeries
      ![X 0, (T : MvPowerSeries (Fin 2) R).subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]]
      ![X 0, F.toPowerSeries.subst ![(X 1 : MvPowerSeries (Fin 3) R), X 2]]
      (Fin.forall_fin_two.mpr ⟨by
        simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
          constantCoeff_X], hsub _ _ hT0 (hX 1 2)⟩)
      (Fin.forall_fin_two.mpr ⟨by
        simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero,
          constantCoeff_X], hsub _ _ F.zero_constantCoeff (hX 1 2)⟩) hPF
      (Fin.forall_fin_two.mpr ⟨by
        simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Matrix.cons_val_zero], hu 1 2⟩)
    have hA : truncTotal (m + 1) (F.toPowerSeries.subst
        ![F.toPowerSeries.subst ![(X 0 : MvPowerSeries (Fin 3) R), X 1], X 2]) =
        truncTotal (m + 1) (F.toPowerSeries.subst
        ![(X 0 : MvPowerSeries (Fin 3) R), F.toPowerSeries.subst ![X 1, X 2]]) := by
      rw [F.assoc]
    intro n hn
    have h := congrArg (MvPolynomial.coeff n) (hL.trans (hA.trans hR.symm))
    rwa [coeff_truncTotal _ (by omega), coeff_truncTotal _ (by omega)] at h
  comm := by
    set T := truncTotal (m + 1) F.toPowerSeries
    have hb : ∀ q : MvPolynomial (Fin 2) R,
        MvPolynomial.aeval ![(X 1 : MvPowerSeries (Fin 2) R), X 0] q =
          ((MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) q : MvPolynomial (Fin 2) R) :
            MvPowerSeries (Fin 2) R) := by
      intro q
      have : (MvPolynomial.aeval ![(X 1 : MvPowerSeries (Fin 2) R), X 0]).toRingHom =
          MvPolynomial.coeToMvPowerSeries.ringHom.comp
            (MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1)).toRingHom := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe, MvPolynomial.algHom_C, algebraMap_apply, Algebra.algebraMap_self,
            RingHom.id_apply, RingHom.coe_comp, Function.comp_apply, MvPolynomial.algebraMap_eq,
            MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C]
        · intro i
          fin_cases i <;>
            simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, AlgHom.toRingHom_eq_coe,
              Fin.zero_eta, Fin.mk_one, RingHom.coe_coe, MvPolynomial.aeval_X,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
              RingHom.coe_comp, Function.comp_apply, MvPolynomial.rename_X,
              Equiv.swap_apply_left, Equiv.swap_apply_right,
              MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X]
      exact DFunLike.congr_fun this q
    have hb0 : ∀ i, (![(X 1 : MvPowerSeries (Fin 2) R), X 0] i).constantCoeff = 0 := by
      intro i; fin_cases i <;>
        simp only [Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, Fin.zero_eta, Fin.mk_one,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, constantCoeff_X]
    have hPF : truncTotal (m + 1) (T : MvPowerSeries (Fin 2) R) =
        truncTotal (m + 1) F.toPowerSeries :=
      (truncTotal_coe_eq_self_iff T m.succ_ne_zero).mpr (totalDegree_truncTotal_lt _ m.succ_ne_zero)
    have h1 : truncTotal (m + 1) ((T : MvPowerSeries (Fin 2) R).subst
        ![(X 1 : MvPowerSeries (Fin 2) R), X 0]) = T := by
      rw [truncTotal_subst hb0, hPF, ← truncTotal_subst hb0, ← FormalGroup.IsComm.comm]
    have h2 : truncTotal (m + 1) ((T : MvPowerSeries (Fin 2) R).subst
        ![(X 1 : MvPowerSeries (Fin 2) R), X 0]) = MvPolynomial.rename (Equiv.swap 0 1) T := by
      rw [subst_coe, hb, truncTotal_coe_eq_self_iff _ m.succ_ne_zero]
      exact (MvPolynomial.totalDegree_rename_le _ _).trans_lt
        (totalDegree_truncTotal_lt _ m.succ_ne_zero)
    rw [subst_coe, hb, ← h2, h1]

end FormalGroup

namespace AlgebraicGeometry.FunctorOfPoints

universe v u

open CategoryTheory MonoidalCategory

variable (R : Type u) [CommRing R]

/-- The additive group scheme `𝔾ₐ` over `R` as a functor of points on `R`-algebras, `A ↦ (A, +)`.
Its underlying functor is the affine line `forget (CommAlgCat R)`, under its own name: the group
object structure (`AddGrpObj`, in the cartesian monoidal category `CommAlgCat R ⥤ Type v`) is an
instance on `additiveGroup R` only, not on the affine line.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 63, prose.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
def additiveGroup : CommAlgCat.{v} R ⥤ Type v := forget (CommAlgCat.{v} R)

/-- `𝔾ₐ` is an additive group object: zero, addition and negation are those of each `R`-algebra
`A`, natural because algebra maps are additive.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 63, prose.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
instance : AddGrpObj (additiveGroup.{v} R) where
  zero :=
    { app A := TypeCat.ofHom (fun _ => (0 : A) : PUnit → A)
      naturality A B f := by ext; exact (map_zero f.hom).symm }
  add :=
    { app A := TypeCat.ofHom (fun p => p.1 + p.2 : A × A → A)
      naturality A B f := by
        ext p
        obtain ⟨a, b⟩ : A × A := p
        exact (map_add f.hom a b).symm }
  neg :=
    { app A := TypeCat.ofHom (fun a => -a : A → A)
      naturality A B f := by
        ext a
        exact (map_neg f.hom (show A from a)).symm }
  zero_add := by
    ext A p
    obtain ⟨u, a⟩ : PUnit × A := p
    exact zero_add a
  add_zero := by
    ext A p
    obtain ⟨a, u⟩ : A × PUnit := p
    exact add_zero a
  add_assoc := by
    ext A p
    obtain ⟨⟨a, b⟩, c⟩ : (A × A) × A := p
    exact add_assoc a b c
  left_neg := by
    ext A a
    exact neg_add_cancel (show A from a)
  right_neg := by
    ext A a
    exact add_neg_cancel (show A from a)

/-- The action map of the `𝔾ₐ`-scheme `A¹⟨n⟩`, `𝔾ₐ ⊗ A¹ → A¹`, `(a, x) ↦ x - d_n a`, where
`d_n = Nat.primePowerBase n` is the integer in `C_n`. The tensor product is that of the cartesian
monoidal category `CommAlgCat R ⥤ Type v` (pointwise product).
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 63, prose.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
def gaShiftAction (n : ℕ) :
    additiveGroup.{v} R ⊗ forget (CommAlgCat.{v} R) ⟶ forget (CommAlgCat.{v} R) where
  app A := TypeCat.ofHom (fun p => p.2 - (n.primePowerBase : A) * p.1 : A × A → A)
  naturality A B f := by
    ext p
    obtain ⟨a, x⟩ : A × A := p
    change f.hom x - (n.primePowerBase : B) * f.hom a = f.hom (x - (n.primePowerBase : A) * a)
    simp only [map_sub, map_mul, map_natCast]

/-- The `𝔾ₐ`-scheme `A¹⟨n⟩`: the affine line `forget (CommAlgCat R)` with the action of the
additive group object `𝔾ₐ` given by `gaShiftAction R n`, `(a, x) ↦ x - d_n a`, where
`d_n = Nat.primePowerBase n` is the integer in `C_n`. Mathlib's `AddModObj` is a left action
`𝔾ₐ ⊗ X → X`; since `𝔾ₐ` is commutative, it is the source's right action
`A¹⟨n⟩ × 𝔾ₐ → A¹⟨n⟩`, `(x, a) ↦ x - d_n a`, with the factors swapped. A definition, not an
instance: the affine line carries one such action for each `n`.
See more: Goerss, Quasi-coherent sheaves on the moduli stack of formal groups, p. 63, prose.
Catalogue: ht-con-the-ga-scheme-a-1-n. -/
abbrev shiftedAffineLine (n : ℕ) :
    AddModObj (additiveGroup.{v} R) (forget (CommAlgCat.{v} R)) where
  vadd := gaShiftAction R n
  zero_vadd := by
    ext A p
    obtain ⟨u, x⟩ : PUnit × A := p
    change x - (n.primePowerBase : A) * 0 = x
    rw [mul_zero, sub_zero]
  add_vadd := by
    ext A p
    obtain ⟨⟨a, b⟩, x⟩ : (A × A) × A := p
    change x - (n.primePowerBase : A) * (a + b) =
      (x - (n.primePowerBase : A) * b) - (n.primePowerBase : A) * a
    ring

end AlgebraicGeometry.FunctorOfPoints
