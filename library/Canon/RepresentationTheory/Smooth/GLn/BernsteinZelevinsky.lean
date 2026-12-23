import Canon.GroupTheory.Coxeter.Parabolic
import Canon.RepresentationTheory.Smooth.GLn.Derivative
import Canon.RepresentationTheory.Smooth.LGroup.Length
import Mathlib.GroupTheory.Coxeter.Length
import Mathlib.MeasureTheory.Measure.Haar.DistribChar

universe u

noncomputable section

open Matrix CategoryTheory
open scoped NNReal

namespace Matrix.GeneralLinearGroup

variable (F : Type*) [Field F] [TopologicalSpace F] [IsTopologicalRing F] [LocallyCompactSpace F]

/-- The character `ν(g) = |det g|` of `GL(ι, F)`, `|·|` the standard norm `d(ax) = |a| dx` of
`F`.
See more: bernstein-zelevinsky-induced, 4.2.
Catalogue: nt-def-the-character-det-of-gl-n-f. -/
def normDet (ι : Type*) [Fintype ι] [DecidableEq ι] : GL ι F →* ℝ≥0 :=
  (MeasureTheory.distribHaarChar F).comp det

variable {ι κ κ₁ κ₂ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- `Q_b`: the `g` with `g_{ij} = 0` whenever `b j < b i` (block upper-triangular for `b`).
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def boolBlockTriangularSubgroup (b : ι → Bool) : Subgroup (GL ι F) where
  carrier := {g | (g : Matrix ι ι F).BlockTriangular b}
  mul_mem' {a c} ha hc := by
    simp only [Set.mem_ofPred_eq, Units.val_mul] at ha hc ⊢
    exact ha.mul hc
  one_mem' := blockTriangular_one
  inv_mem' {g} hg := by
    have := g.invertible
    simp only [Set.mem_ofPred_eq, coe_units_inv] at hg ⊢
    exact blockTriangular_inv_of_blockTriangular hg

/-- The Levi projection `P ∩ Q_b → GL(κ, F)`, `g ↦ (g_{e(i) e(j)})`, onto the block `b = c`
indexed by `e : κ ↪ ι`.
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def blockDiagonalProjection (P : Subgroup (GL ι F)) (b : ι → Bool) (c : Bool) (e : κ → ι)
    (he : Function.Injective e) (hc : ∀ x, b x = c ↔ ∃ y, e y = x) :
    (boolBlockTriangularSubgroup F b).subgroupOf P →* GL κ F :=
  MonoidHom.toHomUnits
    { toFun := fun g => ((g.1 : GL ι F) : Matrix ι ι F).submatrix e e
      map_one' := submatrix_one _ he
      map_mul' := fun g h => by
        ext i j
        have hg : BlockTriangular ((g.1 : GL ι F) : Matrix ι ι F) b := g.2
        have hh : BlockTriangular ((h.1 : GL ι F) : Matrix ι ι F) b := h.2
        simp only [Subgroup.coe_mul, Units.val_mul, submatrix_apply, mul_apply]
        refine Eq.symm (Fintype.sum_of_injective e he _ _ (fun x hx => ?_) fun _ => rfl)
        have hx' : ¬ b x = c := fun h' => hx ((hc x).1 h')
        have hi := (hc (e i)).2 ⟨i, rfl⟩
        have hj := (hc (e j)).2 ⟨j, rfl⟩
        cases c <;> simp only [Bool.not_eq_false, Bool.not_eq_true] at hx'
        · rw [hh (by rw [hj, hx']; decide), mul_zero]
        · rw [hg (by rw [hi, hx']; decide), zero_mul] }

/-- The character `mod_U^{1/2} ε = ν(a)^{m/2} ν(d)^{-k/2}` of `H = MU`, `a ∈ GL(κ₁)`,
`d ∈ GL(κ₂)` its Levi blocks, `k = |κ₁|`, `m = |κ₂|`, `U` the rows of `κ₁` and
columns of `κ₂`.
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def blockModulusSqrt {H : Type*} [Group H] (a : H →* GL κ₁ F) (d : H →* GL κ₂ F) :
    H →* ℂˣ where
  toFun h := Units.mk0 ((NNReal.sqrt (normDet F κ₁ (a h) ^ Fintype.card κ₂ /
      normDet F κ₂ (d h) ^ Fintype.card κ₁) : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2
      (NNReal.sqrt_pos.2 (div_pos (pow_pos MeasureTheory.distribHaarChar_pos _)
        (pow_pos MeasureTheory.distribHaarChar_pos _))).ne'))
  map_one' := Units.ext (by simp only [map_one, one_pow, div_one, NNReal.sqrt_one, NNReal.coe_one,
    Complex.ofReal_one, Units.val_mk0, Units.val_one])
  map_mul' x y := Units.ext (by simp only [map_mul, mul_pow, mul_div_mul_comm, NNReal.sqrt_mul,
    NNReal.coe_mul, Complex.ofReal_mul, Units.val_mk0, Units.val_mul])

variable {F} {V₁ V₂ V W : Type*} [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂]
  [Module ℂ V₂] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The representation `h ↦ mod_U^{1/2} ε(h) · (σ₁ ⊠ σ₂)(a(h), d(h))` of `H = P ∩ Q_b` that
`i_{U,ε}` induces, `a`, `d` its Levi blocks (`b = false`, `b = true`), lying in `M₁`, `M₂`, and
`mod_U^{1/2} ε = ν(a)^{m/2} ν(d)^{-k/2}` (`blockModulusSqrt`).
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def blockInducingRep (P : Subgroup (GL ι F)) (b : ι → Bool) (e₁ : κ₁ → ι)
    (e₂ : κ₂ → ι) (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hc₁ : ∀ x, b x = false ↔ ∃ y, e₁ y = x)
    (hc₂ : ∀ x, b x = true ↔ ∃ y, e₂ y = x)
    (M₁ : Subgroup (GL κ₁ F)) (M₂ : Subgroup (GL κ₂ F))
    (h₁ : ∀ h, blockDiagonalProjection F P b false e₁ he₁ hc₁ h ∈ M₁)
    (h₂ : ∀ h, blockDiagonalProjection F P b true e₂ he₂ hc₂ h ∈ M₂)
    (σ₁ : Representation ℂ M₁ V₁) (σ₂ : Representation ℂ M₂ V₂) :=
  Representation.twist
    ((σ₁.extTensor σ₂).comp
      (((blockDiagonalProjection F P b false e₁ he₁ hc₁).codRestrict M₁ h₁).prod
        ((blockDiagonalProjection F P b true e₂ he₂ hc₂).codRestrict M₂ h₂)))
    (blockModulusSqrt F (blockDiagonalProjection F P b false e₁ he₁ hc₁)
      (blockDiagonalProjection F P b true e₂ he₂ hc₂))

/-- `i_{U,ε}(σ₁ ⊠ σ₂) = c-Ind_H^P(mod_U^{1/2} ε · (σ₁ ⊠ σ₂)(a(h), d(h)))`,
`H = P ∩ Q_b`, the induction of `blockInducingRep`.
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def blockInducedRep (P : Subgroup (GL ι F)) (b : ι → Bool) (e₁ : κ₁ → ι)
    (e₂ : κ₂ → ι) (he₁ : Function.Injective e₁) (he₂ : Function.Injective e₂)
    (hc₁ : ∀ x, b x = false ↔ ∃ y, e₁ y = x)
    (hc₂ : ∀ x, b x = true ↔ ∃ y, e₂ y = x)
    (M₁ : Subgroup (GL κ₁ F)) (M₂ : Subgroup (GL κ₂ F))
    (h₁ : ∀ h, blockDiagonalProjection F P b false e₁ he₁ hc₁ h ∈ M₁)
    (h₂ : ∀ h, blockDiagonalProjection F P b true e₂ he₂ hc₂ h ∈ M₂)
    (σ₁ : Representation ℂ M₁ V₁) (σ₂ : Representation ℂ M₂ V₂) :=
  ((boolBlockTriangularSubgroup F b).subgroupOf P).compactInducedRep
    (blockInducingRep P b e₁ e₂ he₁ he₂ hc₁ hc₂ M₁ M₂ h₁ h₂ σ₁ σ₂)

/-- Case (II): `ρ × τ ∈ Alg P_{k+p+1}` for `ρ ∈ Alg G_k`, `τ ∈ Alg P_{p+1}`; `G_k`
upper-left, `P_{p+1}` lower-right, `U = U^k`, `ε = 1`.
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def glMirabolicProduct (k p : ℕ) (ρ : Representation ℂ (GL (Fin k) F) V)
    (τ : Representation ℂ (mirabolic F (Fin.last p)) W) :=
  blockInducedRep (mirabolic F (Fin.last (k + p))) (fun i => decide (k ≤ (i : ℕ)))
    (fun y : Fin k => (⟨y, by omega⟩ : Fin (k + p + 1)))
    (fun y : Fin (p + 1) => (⟨k + y, by omega⟩ : Fin (k + p + 1)))
    (fun _ _ h => Fin.ext (Fin.ext_iff.1 h :)) (fun _ _ h => Fin.ext (Nat.add_left_cancel
      (congrArg Fin.val h)))
    (fun x => ⟨fun h =>
        ⟨⟨x, by simpa only [decide_eq_false_iff_not, not_le] using h⟩, rfl⟩,
      by rintro ⟨y, rfl⟩; simpa only [decide_eq_false_iff_not, not_le] using y.2⟩)
    (fun x => ⟨fun h => ⟨⟨x - k, by have := x.2; omega⟩, Fin.ext (by
      simp only [decide_eq_true_eq] at h; change k + (x.1 - k) = x.1; omega)⟩,
      by rintro ⟨y, rfl⟩; simp only [decide_eq_true_eq]; exact Nat.le_add_right k y⟩)
    ⊤ (mirabolic F (Fin.last p)) (fun _ => Subgroup.mem_top _)
    (fun h => (mem_mirabolic F).2 <| funext fun j =>
      (congrFun ((mem_mirabolic F).1 h.1.2) _).trans (by
        simp only [Pi.single_apply, Fin.ext_iff, Fin.val_last, Nat.add_left_cancel_iff]))
    (ρ.comp (⊤ : Subgroup (GL (Fin k) F)).subtype) τ

/-- Case (III): `τ × ρ ∈ Alg P_{m+p+1}` for `τ ∈ Alg P_{p+1}`, `ρ ∈ Alg G_m`; `G_m`
upper-left, `P_{p+1}` lower-right, `U` its rows `m+1, …, n-1` against the columns of `G_m`,
`ε(m₁, m₂) = ν(m₂)^{-1/2}`.
See more: bernstein-zelevinsky-induced, 4.12.
Catalogue: nt-con-product-functors-combining-representations-of-g-k-and-p-m. -/
def mirabolicGLProduct (p m : ℕ) (τ : Representation ℂ (mirabolic F (Fin.last p)) W)
    (ρ : Representation ℂ (GL (Fin m) F) V) :=
  blockInducedRep (mirabolic F (Fin.last (m + p))) (fun i => decide ((i : ℕ) < m))
    (fun y : Fin (p + 1) => (⟨m + y, by omega⟩ : Fin (m + p + 1)))
    (fun y : Fin m => (⟨y, by omega⟩ : Fin (m + p + 1)))
    (fun _ _ h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)))
    (fun _ _ h => Fin.ext (Fin.ext_iff.1 h :))
    (fun x => ⟨fun h => ⟨⟨x - m, by have := x.2; omega⟩, Fin.ext (by
      simp only [decide_eq_false_iff_not, not_lt] at h; change m + (x.1 - m) = x.1; omega)⟩,
      by rintro ⟨y, rfl⟩; simp only [decide_eq_false_iff_not, not_lt]
         exact Nat.le_add_right m y⟩)
    (fun x => ⟨fun h => ⟨⟨x, by simpa only [decide_eq_true_eq] using h⟩, rfl⟩,
      by rintro ⟨y, rfl⟩; simpa only [decide_eq_true_eq] using y.2⟩)
    (mirabolic F (Fin.last p)) ⊤
    (fun h => (mem_mirabolic F).2 <| funext fun j =>
      (congrFun ((mem_mirabolic F).1 h.1.2) _).trans (by
        simp only [Pi.single_apply, Fin.ext_iff, Fin.val_last, Nat.add_left_cancel_iff]))
    (fun _ => Subgroup.mem_top _) τ (ρ.comp (⊤ : Subgroup (GL (Fin m) F)).subtype)

end Matrix.GeneralLinearGroup

open Matrix.GeneralLinearGroup

section Ring

variable (F : Type) [Field F] [TopologicalSpace F] [IsTopologicalRing F]

/-- The representation ring `R = ⊕_{n ≥ 0} R_n` of the `G_n = GL(n, F)`, `R_n` the Grothendieck
group of finite-length smooth representations, free on `Irr G_n`.
See more: bernstein-zelevinsky-induced, §4.5.
Catalogue: nt-con-bernstein-zelevinsky-representation-ring. -/
abbrev BernsteinZelevinskyRing : Type _ :=
  DirectSum ℕ fun n => SmoothRep.IrrClasses (GL (Fin n) F) →₀ ℤ

namespace BernsteinZelevinskyRing

variable {F}

/-- The class `[π] = Σ_{ω ∈ JH⁰(π)} ω ∈ R_n ⊆ R` of a finite-length `π ∈ Alg G_n`.
See more: bernstein-zelevinsky-induced, §4.5.
Catalogue: nt-con-bernstein-zelevinsky-representation-ring. -/
def classOf {n : ℕ} (π : SmoothRep (GL (Fin n) F)) (h : π.obj.ρ.length ≠ ⊤) :
    BernsteinZelevinskyRing F :=
  DirectSum.of _ n ((π.jordanHolderMultiset h).map fun ω => Finsupp.single ω (1 : ℤ)).sum

variable [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))]

/-- The graded multiplication `[π₁]·[π₂] = [π₁ × π₂]` and the additive operator
`D[π] = Σ_{k=0}^n [π^{(k)}]` of `R` (derivatives for `ψ`), given by their values on classes.
See more: bernstein-zelevinsky-induced, §4.5.
Catalogue: nt-con-bernstein-zelevinsky-representation-ring. -/
structure Operations (ψ : AddChar F ℂ) where
  /-- The multiplication of `R`. -/
  mul : BernsteinZelevinskyRing F →+ BernsteinZelevinskyRing F →+ BernsteinZelevinskyRing F
  /-- The operator `D`. -/
  derivative : BernsteinZelevinskyRing F →+ BernsteinZelevinskyRing F
  /-- `[π₁]·[π₂] = [π₁ × π₂]`. -/
  mul_classOf : ∀ (n : Fin 2 → ℕ) [LocallyCompactSpace (blockUpperParabolic F n)]
    (π : ∀ i, SmoothRep (GL (Fin (n i)) F)) (h : ∀ i, (π i).obj.ρ.length ≠ ⊤)
    (X : SmoothRep (GL (Fin (∑ i, n i)) F)) (hX : X.obj.ρ.length ≠ ⊤),
    Nonempty (X.obj ≅
        Rep.of (Representation.bernsteinZelevinskyProduct n fun i => (π i).obj.ρ)) →
      mul (classOf (π 0) (h 0)) (classOf (π 1) (h 1)) = classOf X hX
  /-- `D[π] = Σ_{k=0}^n [π^{(k)}]`. -/
  derivative_classOf : ∀ (n : ℕ) (π : SmoothRep (GL (Fin n) F)) (h : π.obj.ρ.length ≠ ⊤)
    (X : ∀ k : Fin (n + 1), SmoothRep (GL (Fin (n - k)) F))
    (hX : ∀ k, (X k).obj.ρ.length ≠ ⊤),
    (∀ k : Fin (n + 1), Nonempty ((X k).obj ≅ Rep.bernsteinZelevinskyDerivativeGL ψ (n - k) k
      ((Nat.sub_add_cancel k.is_le).symm ▸ π.obj))) →
      derivative (classOf π h) = ∑ k, classOf (X k) (hX k)

end BernsteinZelevinskyRing

end Ring

namespace Rep

variable {F : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [∀ p, LocallyCompactSpace (mirabolic F (Fin.last p))]

/-- `π ∈ Alg G_n` is non-degenerate: its `n`-th derivative `π^{(n)} ∈ Alg G_0` is nonzero
(degenerate: `π^{(n)} = 0`).
See more: bernstein-zelevinsky-induced, 4.7.
Catalogue: nt-def-non-degenerate-and-degenerate-representations-of-g-n-or-p-n. -/
def IsNondegenerate (ψ : AddChar F ℂ) {n : ℕ} (π : Rep.{u} ℂ (GL (Fin n) F)) : Prop :=
  Nontrivial (bernsteinZelevinskyDerivativeGL ψ 0 n ((Nat.zero_add n).symm ▸ π))

/-- `τ ∈ Alg P_{p+1}` is non-degenerate: `τ^{(p+1)} ∈ Alg G_0` is nonzero (degenerate: `= 0`).
See more: bernstein-zelevinsky-induced, 4.7.
Catalogue: nt-def-non-degenerate-and-degenerate-representations-of-g-n-or-p-n. -/
def IsNondegenerateMirabolic (ψ : AddChar F ℂ) {p : ℕ}
    (τ : Rep.{u} ℂ (mirabolic F (Fin.last p))) : Prop :=
  Nontrivial (bernsteinZelevinskyDerivative ψ 0 p ((Nat.zero_add p).symm ▸ τ))

end Rep

namespace CoxeterSystem

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- `[W/W_Ω]`: the minimal-length representatives `w` of the cosets `wW_Ω`,
`W_Ω = ⟨s_i : i ∈ Ω⟩` (`parabolicSubgroup`). `[W_Θ\W]` is `minRightCosetReps`.
See more: casselman-admissible-representations, §1.1, unnumbered.
Catalogue: nt-con-canonical-splittings-w-w-w-w-w-w-w. -/
def minimalLeftCosetReps (Ω : Set B) : Set W :=
  {w | ∀ u ∈ cs.parabolicSubgroup Ω, cs.length w ≤ cs.length (w * u)}

/-- `[W_Θ\W/W_Ω]`: the minimal-length representatives `w` of the double cosets `W_ΘwW_Ω`.
See more: casselman-admissible-representations, §1.1, unnumbered.
Catalogue: nt-con-canonical-splittings-w-w-w-w-w-w-w. -/
def minimalDoubleCosetReps (Θ Ω : Set B) : Set W :=
  {w | ∀ u ∈ cs.parabolicSubgroup Θ, ∀ v ∈ cs.parabolicSubgroup Ω,
    cs.length w ≤ cs.length (u * w * v)}

end CoxeterSystem
