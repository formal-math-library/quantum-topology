/-
The ribbon category `Rep_ħ^fd(G)` of a connected reductive group: the representations of the
quantum group over formal power series that are free of finite rank, with their braiding and
their ribbon structure.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.TensorCat.LinearRibbonCat
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonLaurent
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.PowerSeries.Exp

/-!
# The ribbon category `Rep_ħ^fd(G)`

Let `G` be a connected reductive group with weight lattice `Λ`, given by its root datum.  Over
the ring `ℂ⟦ħ⟧` of formal power series the element `q = exp ħ` is a unit, so that the category
`Rep_q(G)` of `QuantumGroup.LusztigRep` is defined over `ℂ⟦ħ⟧` at this parameter.  Its objects
whose underlying `ℂ⟦ħ⟧`-module is free of finite rank form the full subcategory `Rep_ħ^fd(G)`:
it is the category `QuantumGroup.FreeLusztigRep G k q` for `k = ℂ⟦ħ⟧` and `q = exp ħ`, which is
monoidal, `ℂ⟦ħ⟧`-linear and has duals.  As `ℂ⟦ħ⟧` is a principal ideal domain, its objects are
also the finitely generated projective objects of `Rep_q(G)`.

The ring `ℂ⟦ħ⟧` is an integral domain in which `2 ≠ 0`, and `exp ħ` is not a root of unity.
Hence, for an integer `d ≠ 0`, a form `B` with values in `(1/d)ℤ` and a homomorphism
`φ : Λ → ℤ/2`, and for the image `exp (ħ / d)` of `q^(1/d)`, the category has exactly one
braiding with the values of the braiding of `q^B` on highest weight vectors and exactly one
ribbon structure with the values of the one of `φ`.

## Main definitions

* `QuantumGroup.formalParameter`, `QuantumGroup.formalRoot d`: the units `exp ħ` and
  `exp (ħ / d)` of `ℂ⟦ħ⟧`.
* `QuantumGroup.FormalLusztigRep.ribbonCategory d hd B hsymm hroot φ hφ`: the ribbon category
  `Rep_ħ^fd(G)` of the data `d`, `B`, `φ`, an object of `TensorCat.LinearRibbonCat ℂ⟦ħ⟧`.
-/


open PowerSeries CategoryTheory MonoidalCategory

noncomputable section

namespace QuantumGroup

/-- The formal quantum parameter `q = exp ħ = ∑ ħ ^ n / n!`, as a unit of the ring `ℂ⟦ħ⟧` of
formal power series in the variable `ħ = X`; its inverse is `exp (-ħ)`. -/
def formalParameter : ℂ⟦X⟧ˣ where
  val := exp ℂ
  inv := evalNegHom (exp ℂ)
  val_inv := exp_mul_exp_neg_eq_one
  inv_val := (mul_comm _ _).trans exp_mul_exp_neg_eq_one

/-- The parameter `exp ħ` is not a root of unity: the coefficient of `ħ` in its `n`-th power is
`n`. -/
theorem formalParameter_pow_ne_one (n : ℕ) (hn : n ≠ 0) : formalParameter ^ n ≠ 1 := by
  intro h
  have h1 : coeff 1 (exp ℂ ^ n) = 0 := by
    have h2 : ((formalParameter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := by rw [h, Units.val_one]
    rw [Units.val_pow_eq_pow_val] at h2
    exact (congrArg (coeff 1) h2).trans (by rw [coeff_one, if_neg one_ne_zero])
  rw [exp_pow_eq_rescale_exp, coeff_rescale, coeff_exp] at h1
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, map_one, mul_one,
    Nat.cast_eq_zero] at h1
  exact hn h1

/-- In the ring `ℂ⟦ħ⟧` the element `2` is not zero. -/
theorem two_ne_zero_formal : (2 : ℂ⟦X⟧) ≠ 0 := fun h => by
  have h1 := congrArg constantCoeff h
  rw [map_ofNat, map_zero] at h1
  exact two_ne_zero h1

/-- The unit `exp (ħ / d)` of `ℂ⟦ħ⟧`, for an integer `d`: the image of `q^(1/d)`; its inverse is
`exp (-ħ / d)`. -/
def formalRoot (d : ℤ) : ℂ⟦X⟧ˣ where
  val := rescale ((d : ℂ)⁻¹) (exp ℂ)
  inv := rescale (-(d : ℂ)⁻¹) (exp ℂ)
  val_inv := by rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]; simp
  inv_val := by rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero]; simp

/-- The `d`-th power of `exp (ħ / d)` is `exp ħ`, for every nonzero integer `d`. -/
theorem formalRoot_zpow {d : ℤ} (hd : d ≠ 0) : formalRoot d ^ d = formalParameter := by
  have hn : ∀ n : ℕ, ((formalRoot d ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      rescale ((n : ℂ) * (d : ℂ)⁻¹) (exp ℂ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      change rescale _ (exp ℂ) * rescale ((d : ℂ)⁻¹) (exp ℂ) = _
      rw [exp_mul_exp_eq_exp_add]
      congr 2
      push_cast
      ring
  have hn' : ∀ n : ℕ, (((formalRoot d)⁻¹ ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      rescale (-((n : ℂ) * (d : ℂ)⁻¹)) (exp ℂ) := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      change rescale _ (exp ℂ) * rescale (-(d : ℂ)⁻¹) (exp ℂ) = _
      rw [exp_mul_exp_eq_exp_add]
      congr 2
      push_cast
      ring
  have hd' : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
  refine Units.ext ?_
  change _ = exp ℂ
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · rw [zpow_natCast, hn, Int.cast_natCast, mul_inv_cancel₀ (by simpa using hd'), rescale_one]
    rfl
  · rw [zpow_neg, zpow_natCast, ← inv_pow, hn']
    have h1 : -((n : ℂ) * (((-(n : ℤ) : ℤ) : ℂ))⁻¹) = 1 := by
      have h2 : ((n : ℂ)) ≠ 0 := by
        intro h
        apply hd'
        push_cast
        rw [h, neg_zero]
      push_cast
      field_simp
    rw [h1, rescale_one]
    rfl

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ]

/-- The category `Rep_ħ^fd(G)` of a connected reductive group `G` with weight lattice `Λ`: the
full subcategory of the category `Rep_q(G)` over the ring `ℂ⟦ħ⟧` of formal power series, at the
parameter `q = exp ħ`, of the objects whose underlying `ℂ⟦ħ⟧`-module is free of finite rank. -/
abbrev FormalLusztigRep (G : ReductiveDatum I Λ) : Type _ :=
  FreeLusztigRep G ℂ⟦X⟧ formalParameter

namespace FormalLusztigRep

variable {G : ReductiveDatum I Λ}

/-- A pair `(c, θ)` of a braiding `c` of the monoidal category `Rep_ħ^fd(G)` and of a natural
automorphism `θ` of its identity functor has the values of the data `D`: the braiding `c` has
the values of the braiding of `q^B` on highest weight vectors, `c (v ⊗ w) = q^B (x, y) • w ⊗ v`
for a highest weight vector `v` of degree `x` and a vector `w` of degree `y`, and `θ` is a
ribbon structure for `c` with the values of the ribbon structure of `φ`,
`θ v = ((-1) ^ φ(x) * q^B (x, x + 2ρ)) • v`. -/
def IsRibbonPair (D : RibbonDatum G ℂ⟦X⟧ formalParameter)
    (R : BraidedCategory (FormalLusztigRep G) ×
      (𝟭 (FormalLusztigRep G) ≅ 𝟭 (FormalLusztigRep G))) : Prop :=
  letI := R.1
  FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R.2

/-- **The braiding and the ribbon structure of `Rep_ħ^fd(G)` exist and are unique** for all
data `D`: there is exactly one pair of a braiding with the values of the braiding of `q^B` on
highest weight vectors and of a ribbon structure for it with the values of the one of `φ`,
because `ℂ⟦ħ⟧` is an integral domain in which `2 ≠ 0` and `exp ħ` is not a root of unity.  The
braiding is the one of the R-matrix of the form `q^B`, the composite of the quasi-R-matrix, the
multiplication by `q^B` and the exchange of the factors, and the twist is the one of the pivotal
structure `(-1) ^ φ K_2ρ` and of the Drinfeld morphism of this braiding. -/
theorem existsUnique_isRibbonPair (D : RibbonDatum G ℂ⟦X⟧ formalParameter) :
    ∃! R : BraidedCategory (FormalLusztigRep G) ×
        (𝟭 (FormalLusztigRep G) ≅ 𝟭 (FormalLusztigRep G)), IsRibbonPair D R := by
  obtain ⟨C, θ, h⟩ := D.exists_isRMatrixBraiding_isRibbonTwist_of_isDomain two_ne_zero_formal
    formalParameter_pow_ne_one
  refine ⟨(C, θ), h, ?_⟩
  rintro ⟨C', θ'⟩ h'
  obtain rfl : C' = C := D.isRMatrixBraiding_unique two_ne_zero_formal
    formalParameter_pow_ne_one C' C h'.1 h.1
  obtain rfl : θ' = θ := D.isRibbonTwist_unique two_ne_zero_formal formalParameter_pow_ne_one
    θ' θ h'.2 h.2
  rfl

/-- The braiding and the ribbon structure of `Rep_ħ^fd(G)` for the data `D`: the one pair
`(c, θ)` of a braiding `c` of the monoidal category `Rep_ħ^fd(G)` and of a ribbon structure `θ`
for `c` that has the values of `D`, together with its two properties: it has these values, and
every pair that has them is equal to it (`existsUnique_isRibbonPair`). -/
def ribbonStructure (D : RibbonDatum G ℂ⟦X⟧ formalParameter) :
    {R : BraidedCategory (FormalLusztigRep G) ×
        (𝟭 (FormalLusztigRep G) ≅ 𝟭 (FormalLusztigRep G)) //
      IsRibbonPair D R ∧ ∀ R', IsRibbonPair D R' → R' = R} :=
  ⟨(existsUnique_isRibbonPair D).exists.choose,
    (existsUnique_isRibbonPair D).exists.choose_spec,
    fun _ h => (existsUnique_isRibbonPair D).unique h
      (existsUnique_isRibbonPair D).exists.choose_spec⟩

/-- The braiding of `Rep_ħ^fd(G)` for the data `D` has the values of the braiding of `q^B` on
highest weight vectors, and the twist is a ribbon structure for this braiding, a twist of the
braiding such that the twist of a dual object is the dual of the twist, with the values of the
ribbon structure of `φ`. -/
theorem ribbonStructure_spec (D : RibbonDatum G ℂ⟦X⟧ formalParameter) :
    letI := (ribbonStructure D).1.1
    FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D (ribbonStructure D).1.2 :=
  (ribbonStructure D).2.1

/-- The data of `QuantumGroup.RibbonDatum` over `ℂ⟦ħ⟧` at `q = exp ħ` that an integer `d ≠ 0`,
a symmetric form `B` on `Λ` with values in `(1/d)ℤ`, given by its multiple `d B` with integer
values, and a homomorphism `φ : Λ → ℤ/2` vanishing on the simple roots determine: the image of
`q^(1/d)` is `exp (ħ / d)`. -/
def ribbonDatum (d : ℤ) (hd : d ≠ 0) (B : Λ →+ Λ →+ ℤ) (hsymm : ∀ x y, B x y = B y x)
    (hroot : ∀ (x : Λ) (i : I), B x (G.root i) = d * G.rootPairing i x) (φ : Λ →+ ZMod 2)
    (hφ : ∀ i, φ (G.root i) = 0) : RibbonDatum G ℂ⟦X⟧ formalParameter where
  denom := d
  denom_ne_zero := hd
  form := B
  form_symm := hsymm
  form_root := hroot
  qRoot := formalRoot d
  qRoot_zpow := formalRoot_zpow hd
  parity := φ
  parity_root := hφ

/-- The **ribbon category `Rep_ħ^fd(G)`** of a connected reductive group `G` with weight lattice
`Λ`, for an integer `d ≠ 0`, a symmetric bilinear form on `Λ` with values in `(1/d)ℤ`, given by
its multiple `B` with integer values, such that `B(x, α_i) = d (α_i · α_i / 2) ⟨x, α_i^∨⟩`, and
a homomorphism `φ : Λ → ℤ/2` that vanishes on the simple roots.

* Its objects are the objects of `Rep_q(G)` over the ring `ℂ⟦ħ⟧` of formal power series, at
  `q = exp ħ`, whose underlying `ℂ⟦ħ⟧`-module is free of finite rank, and its morphisms are
  those of `Rep_q(G)`: the full subcategory `QuantumGroup.FreeLusztigRep G ℂ⟦ħ⟧ (exp ħ)`, with
  its `ℂ⟦ħ⟧`-linear monoidal structure and its duals.
* Its braiding is the one of the form `q^B`, where the image of `q^(1/d)` is `exp (ħ / d)`: it
  sends `v ⊗ w` to `q^B (x, y) • w ⊗ v` when `v` is a highest weight vector of degree `x` and
  `w` has degree `y`.
* Its ribbon structure is the one of `φ`: the twist multiplies a highest weight vector of
  degree `x` by `(-1) ^ φ(x) * q^B (x, x + 2ρ)`.

Exactly one pair of a braiding and a ribbon structure has these values.

See more: gjs-finiteness-skein-modules p.33
See more: gjs-finiteness-skein-modules p.33
Convention: `B` is given by `d B`; the law `B(x, α_i) = (α_i·α_i/2)⟨x, α_i^∨⟩` for all `x` says that `B` is Weyl-invariant with `B(α_i, α_i) = α_i·α_i`, as the braiding needs; braiding and twist are the unique pair with values `c(v ⊗ w) = q^B(x,y) w ⊗ v`, `θ v = (-1)^φ(x) q^B(x, x+2ρ) v` on highest weight `v`. -/
def ribbonCategory (d : ℤ) (hd : d ≠ 0) (B : Λ →+ Λ →+ ℤ) (hsymm : ∀ x y, B x y = B y x)
    (hroot : ∀ (x : Λ) (i : I), B x (G.root i) = d * G.rootPairing i x) (φ : Λ →+ ZMod 2)
    (hφ : ∀ i, φ (G.root i) = 0) : TensorCat.LinearRibbonCat ℂ⟦X⟧ :=
  letI := (ribbonStructure
    (ribbonDatum d hd (B := B) (hsymm := hsymm) (hroot := hroot) (φ := φ) (hφ := hφ))).1.1
  { Obj := FreeLusztigRep G ℂ⟦X⟧ formalParameter
    twist := (ribbonStructure
      (ribbonDatum d hd (B := B) (hsymm := hsymm) (hroot := hroot) (φ := φ) (hφ := hφ))).1.2
    isRibbon := (ribbonStructure_spec
      (ribbonDatum d hd (B := B) (hsymm := hsymm) (hroot := hroot) (φ := φ) (hφ := hφ))).2.1 }

end FormalLusztigRep

end QuantumGroup

end
