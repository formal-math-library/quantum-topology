import Canon.RepresentationTheory.Categorification.TwoKacMoody.DegenerateAffineHecke

noncomputable section

open FreeAlgebra

namespace AffineHecke.Cyclotomic

/-- Generators `X_a`, `X_a⁻¹`, `T_i` of the affine Hecke algebra `H_n` of `GL_n`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
inductive Gen (n : ℕ)
  | /-- `X_a`. -/ x (a : Fin n)
  | /-- `X_a⁻¹`. -/ xinv (a : Fin n)
  | /-- `T_i`. -/ t (i : Fin (n - 1))

variable {k : Type*} [CommRing k] {n : ℕ}

/-- The relations of `H_n(I, d)`: those of `H_n` (`(T_i - q)(T_i + 1) = 0`, the braid relations,
commuting invertible `X`'s, `T_i X_a = X_a T_i` for `a ≠ i, i + 1`,
`T_i X_{i+1} - X_i T_i = (q - 1) X_{i+1}`) and `∏_{i ∈ supp d} (X_1 - i)^{d(i)} = 0`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
inductive Rel (q : kˣ) (d : kˣ →₀ ℕ) : FreeAlgebra k (Gen n) → FreeAlgebra k (Gen n) → Prop
  | /-- `(T_i - q)(T_i + 1) = 0`. -/ quad (i : Fin (n - 1)) :
      Rel q d ((ι k (.t i) - algebraMap k _ q) * (ι k (.t i) + 1)) 0
  | /-- Distant `T`'s commute. -/ far (i j : Fin (n - 1)) (h : i.1 + 1 < j.1) :
      Rel q d (ι k (.t i) * ι k (.t j)) (ι k (.t j) * ι k (.t i))
  | /-- `T_i T_{i+1} T_i = T_{i+1} T_i T_{i+1}`. -/ braid (i j : Fin (n - 1)) (h : j.1 = i.1 + 1) :
      Rel q d (ι k (.t i) * ι k (.t j) * ι k (.t i)) (ι k (.t j) * ι k (.t i) * ι k (.t j))
  | /-- `X`'s commute. -/ comm (a b : Fin n) :
      Rel q d (ι k (.x a) * ι k (.x b)) (ι k (.x b) * ι k (.x a))
  | /-- `X_a X_a⁻¹ = 1`. -/ inv (a : Fin n) : Rel q d (ι k (.x a) * ι k (.xinv a)) 1
  | /-- `X_a⁻¹ X_a = 1`. -/ inv' (a : Fin n) : Rel q d (ι k (.xinv a) * ι k (.x a)) 1
  | /-- `T_i X_a = X_a T_i` for `a ≠ i, i + 1`. -/
    distant (i : Fin (n - 1)) (a : Fin n) (h : a ≠ QuiverHecke.lft i ∧ a ≠ QuiverHecke.rgt i) :
      Rel q d (ι k (.t i) * ι k (.x a)) (ι k (.x a) * ι k (.t i))
  | /-- `T_i X_{i+1} - X_i T_i = (q - 1) X_{i+1}`. -/ mixed (i : Fin (n - 1)) :
      Rel q d
        (ι k (.t i) * ι k (.x (QuiverHecke.rgt i)) - ι k (.x (QuiverHecke.lft i)) * ι k (.t i))
        (algebraMap k _ ((q : k) - 1) * ι k (.x (QuiverHecke.rgt i)))
  | /-- `∏_{i ∈ supp d} (X_1 - i)^{d(i)} = 0` (no relation when `n = 0`). -/
    cyc (a : Fin n) (h : a.1 = 0) :
      Rel q d (Polynomial.aeval (ι k (.x a))
        (d.prod fun i m => (Polynomial.X - Polynomial.C (i : k)) ^ m)) 0

end AffineHecke.Cyclotomic

/-- The cyclotomic Hecke algebra `H_n(I, d) = kH_n / (∏_{i ∈ I} (X_1 - i)^{d(i)})` over a
commutative ring `k`, for `q ∈ kˣ` and `d : kˣ →₀ ℕ` (`I = supp d ⊆ kˣ`).
See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
abbrev AffineHecke.Cyclotomic (k : Type*) [CommRing k] (n : ℕ) (q : kˣ) (d : kˣ →₀ ℕ) : Type _ :=
  RingQuot (AffineHecke.Cyclotomic.Rel (k := k) (n := n) q d)

namespace AffineHecke.Cyclotomic

variable (k : Type*) [CommRing k] {n : ℕ} (q : kˣ) (d : kˣ →₀ ℕ)

/-- The unit `X_a ∈ H_n(I, d)ˣ`, with inverse the image of the generator `X_a⁻¹`.
See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
def X (a : Fin n) : (AffineHecke.Cyclotomic k n q d)ˣ where
  val := RingQuot.mkAlgHom k (Rel q d) (ι k (.x a))
  inv := RingQuot.mkAlgHom k (Rel q d) (ι k (.xinv a))
  val_inv := by rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.inv a), map_one]
  inv_val := by rw [← map_mul, RingQuot.mkAlgHom_rel k (Rel.inv' a), map_one]

/-- `T_i ∈ H_n(I, d)`. See more: Rouquier, *2-Kac–Moody algebras*, p. 31, prose.
Catalogue: qt-def-cyclotomic-hecke-algebra. -/
def T (i : Fin (n - 1)) : AffineHecke.Cyclotomic k n q d :=
  RingQuot.mkAlgHom k (Rel q d) (ι k (.t i))

end AffineHecke.Cyclotomic

namespace DegenerateAffineHecke.Cyclotomic

variable (k : Type*) [CommRing k] {n ℓ : ℕ} (π : Fin ℓ → k)

set_option hygiene false in
/-- `H^λ_n = H̄_n(I, d)` for `λ = Σ_j ω_{π_j}`: the cyclotomic parameter `d = Σ_j δ_{π_j}`. -/
local notation "𝓗" => Cyclotomic k n (∑ j, Finsupp.single (π j) 1)

/-- `z_κ = ∏_{j=1}^ℓ ∏_{k=1}^{κ(j)} (x_k - π_j)`, taken in `H^λ_n` itself (Lean `n` = Webster's `d`,
the number of strands; strands indexed from `0`: the factor `x_a - π_j` occurs for `a < κ(j)`; the
`x`'s commute, so the order is immaterial). Webster's `z_κ ∈ H^{λ,r} = e_g H^λ e_g` (`r` the rank,
Webster's `n`) is the `e_g`-component of this element.
The display (9.1), like those on pp. 60, 89 and 93, prints the range `k = κ(j)+1, …, n` instead.
This, as we read and formalise it, fails in Lean; the form used here is: `κ(j)` counts the black strands on the left of the `j`-th red
line (p. 29), and `z_κ` stands for the diagram in which these strands cross that line twice
(`y_{i,κ}`, p. 60), so that they carry the factors of column `j`. With at least one strand the
printed product is `0` for `κ = 0`, where `M_κ` must be all of `H^{λ,r}`. In the flag
`V_1 ⊂ V_2 ⊂ ⋯` of p. 90 a strand between the `j`-th and the next red line then goes with `V_j`
(proof of Proposition 9.9); the display for `V^d_κ` there has these indices raised by one.
See more: Webster, *Knot invariants and higher representation theory*, eq. (9.1), p. 90.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
def kappaProd (κ : Fin ℓ → ℕ) : 𝓗 :=
  ((List.finRange ℓ).map fun j => (((List.finRange n).filter fun a => a.1 < κ j).map fun a =>
    RingQuot.mkAlgHom k _ (X k a) - algebraMap k 𝓗 (π j)).prod).prod

/-- Webster's `M_κ = z_κ H^{λ,r} = z_κ e_g H^λ e_g` for the eigenvalue window `W` (Webster:
`W = {1, …, r}`, `r` the rank of `sl_r`, Webster's `n`; Lean `n` = Webster's `d`, the strands):
the `m ∈ z_κ H^λ_n` on which every `∏_{w ∈ W} (x_a - w)` acts nilpotently from the left, a right
`H^λ_n`-submodule of `H^λ_n`. Equal to `z_κ e_g H^λ e_g` whenever `e_g` exists (Prop. 9.9).
Here `z_κ` is `kappaProd`, whose range differs from the printed one, which looks like a misprint; `M_0` is `H^{λ,r}`.
See more: Webster, *Knot invariants and higher representation theory*, eq. (9.1), p. 90; Prop. 9.6.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
def kappaModule (W : Finset k) (κ : Fin ℓ → ℕ) : Submodule (𝓗)ᵐᵒᵖ 𝓗 where
  carrier := {m | m ∈ Submodule.span (𝓗)ᵐᵒᵖ {kappaProd k π κ} ∧ ∀ a, ∃ N : ℕ,
    Polynomial.aeval (RingQuot.mkAlgHom k _ (X k a) : 𝓗)
      (∏ w ∈ W, (Polynomial.X - Polynomial.C w)) ^ N * m = 0}
  zero_mem' := ⟨zero_mem _, fun _ => ⟨0, mul_zero _⟩⟩
  add_mem' {m m'} hm hm' := ⟨add_mem hm.1 hm'.1, fun a => by
    obtain ⟨N, hN⟩ := hm.2 a
    obtain ⟨N', hN'⟩ := hm'.2 a
    have key (y : 𝓗) (h : y ^ N * m = 0) (h' : y ^ N' * m' = 0) : y ^ (N + N') * (m + m') = 0 := by
      have e : y ^ (N + N') * m = 0 := by rw [add_comm, pow_add, mul_assoc, h, mul_zero]
      have e' : y ^ (N + N') * m' = 0 := by rw [pow_add, mul_assoc, h', mul_zero]
      rw [mul_add, e, e', add_zero]
    exact ⟨N + N', key _ hN hN'⟩⟩
  smul_mem' c m hm := ⟨Submodule.smul_mem _ c hm.1, fun a => by
    obtain ⟨N, hN⟩ := hm.2 a
    exact ⟨N, by rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hN, zero_mul]⟩⟩

/-- Webster's `M_κ^i = e(i) z_κ H^{λ,r}`, `i ∈ kⁿ` (Lean `n` = Webster's `d`, the strands; `W` the
eigenvalue window, Webster's `{1, …, r}`): the `m ∈ M_κ` on which every `x_a - i_a` acts
nilpotently from the left (the generalised weight space `e(i) M_κ`; `e_g` is central, so for
`i ∈ Wⁿ` this is `e(i) z_κ H^λ_n`, and it is `0` for other `i`).
See more: Webster, *Knot invariants and higher representation theory*, eq. (9.1), p. 90.
Catalogue: qt-con-the-elements-z-and-modules-m-m-i. -/
def kappaWeightModule (W : Finset k) (κ : Fin ℓ → ℕ) (i : Fin n → k) : Submodule (𝓗)ᵐᵒᵖ 𝓗 where
  carrier := {m | m ∈ kappaModule k π W κ ∧
    ∀ a, ∃ N : ℕ, (RingQuot.mkAlgHom k _ (X k a) - algebraMap k 𝓗 (i a)) ^ N * m = 0}
  zero_mem' := ⟨zero_mem _, fun _ => ⟨0, mul_zero _⟩⟩
  add_mem' {m m'} hm hm' := ⟨add_mem hm.1 hm'.1, fun a => by
    obtain ⟨N, hN⟩ := hm.2 a
    obtain ⟨N', hN'⟩ := hm'.2 a
    have key (y : 𝓗) (h : y ^ N * m = 0) (h' : y ^ N' * m' = 0) : y ^ (N + N') * (m + m') = 0 := by
      have e : y ^ (N + N') * m = 0 := by rw [add_comm, pow_add, mul_assoc, h, mul_zero]
      have e' : y ^ (N + N') * m' = 0 := by rw [pow_add, mul_assoc, h', mul_zero]
      rw [mul_add, e, e', add_zero]
    exact ⟨N + N', key _ hN hN'⟩⟩
  smul_mem' c m hm := ⟨Submodule.smul_mem _ c hm.1, fun a => by
    obtain ⟨N, hN⟩ := hm.2 a
    exact ⟨N, by rw [MulOpposite.smul_eq_mul_unop, ← mul_assoc, hN, zero_mul]⟩⟩

end DegenerateAffineHecke.Cyclotomic
