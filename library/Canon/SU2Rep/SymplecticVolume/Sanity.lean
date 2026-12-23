import Canon.SU2Rep.SymplecticVolume
import Canon.Goldman.CupPairing
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.GenusTwoChart

/-!
# Tests for the Goldman pairing and the symplectic volume

The form `goldmanForm`, the cup product evaluated on the chain of the Fox derivatives of the
product of commutators, for all functions and all families: it is bilinear; on crossed
homomorphisms, when the product of the commutators is `1`, it is alternating and vanishes on
principal crossed homomorphisms, and off the crossed homomorphisms it is not alternating; it is
unchanged under conjugation; for the trivial representation it is the intersection form of the
surface with values in the trace form; explicit values on the torus.

Standard generators: the generators of the torus group and of the surface groups are standard;
generating with product of commutators `1` is not enough.

The Goldman pairing of a group with standard generators, on crossed homomorphisms: formula (3.4)
of the source and the fundamental cycle by Fox derivatives; it is bilinear, alternating, vanishes
on principal crossed homomorphisms and passes to cohomology; it is unchanged under conjugation;
values on the torus, where it is not degenerate; for the family of representations of the torus
group by two rotations, the tangent in the first angle pairs to `2` with the crossed homomorphism
`(m, n) ↦ n J`.

The density `√|det (ω (τᵢ, τⱼ))|`: for a pair of crossed homomorphisms it is the absolute value
of their pairing; it is `2` for the family of representations of the torus group by two
rotations; it is `1` in Darboux coordinates; it vanishes for an odd number of parameters; it
transforms as a density under a change of parameters.

The symplectic volume: a commutative group with standard generators has no irreducible class and
its only measure is a symplectic volume; in genus at most one a group with an irreducible
representation has none; two symplectic volumes agree on parametrised sets; in genus at least
two parametrised classes have measure `0`; in Darboux coordinates it is the Lebesgue measure; it
does not depend on the parametrisation.

Genus two: for the surface group of genus two, an explicit family with six parameters (angles of
`b 0`, `b 1` and of the commutator, and the three twists) is a smooth injective chart of classes
of irreducible representations on a nonempty open set; in its coordinates the form is
`2 ds₀ ∧ dφ₀ + 4 dψ ∧ dη + 2 ds₁ ∧ dφ₁` plus terms in `dφ₀`, `dη`, `dφ₁`, the density is `16`,
and every symplectic volume gives the classes over a set `W` of parameters the measure
`16 * volume W`; so the zero measure is not a symplectic volume and the normalisation is fixed.

The form of the library for a general Lie group: for a group `G` with a homomorphism to `SU(2)`
and a linear map of its Lie algebra to matrices that intertwines the adjoint actions, the pairing
`Goldman.cupPairing` of `B (X, Y) = -Re tr (X Y)` on the chain of the Fox derivatives is
`goldmanPairing`.

The system of standard generators: on the surface group of any genus the pairings formed with
two systems agree up to a sign, the density does not depend on the system, and the condition of
the symplectic volume for the generators of the presentation gives it for all systems.
-/

namespace SU2Rep.SymplecticVolumeSanity

open Matrix Complex

variable {Γ : Type*} [Group Γ]

/-! ### The partial products of commutators -/

/-- The empty product is `1`. -/
theorem commutatorProd_zero {g : ℕ} (a b : Fin g → Γ) : commutatorProd a b 0 = 1 :=
  prod_take_ofFn_zero _

/-- Each partial product is the previous one times the next commutator, on the right. -/
theorem commutatorProd_succ {g : ℕ} (a b : Fin g → Γ) (i : Fin g) :
    commutatorProd a b ((i : ℕ) + 1) =
      commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹) :=
  prod_take_ofFn_succ _ i

/-- The last partial product is the product of all the commutators. -/
theorem commutatorProd_self {g : ℕ} (a b : Fin g → Γ) :
    commutatorProd a b g = (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod :=
  prod_take_ofFn_self _

/-- In genus two the product of the commutators is the first commutator times the second. -/
theorem commutatorProd_two (a b : Fin 2 → Γ) :
    commutatorProd a b 2 =
      (a 0 * b 0 * (a 0)⁻¹ * (b 0)⁻¹) * (a 1 * b 1 * (a 1)⁻¹ * (b 1)⁻¹) := by
  simp [commutatorProd, mul_assoc]

/-! ### The cup product -/

/-- The form `B (X, Y) = -Re tr (X Y)` is positive on `su(2)`: for the trivial representation
the cup product of a function with itself at `(x, x)` is positive when the value at `x` is a
nonzero matrix of `su(2)`. -/
theorem cupForm_one_self_pos (u : Γ → Matrix (Fin 2) (Fin 2) ℂ) (x : Γ) (hu : u x ∈ su2)
    (h0 : u x ≠ 0) : 0 < cupForm (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) u u x x := by
  obtain ⟨p, q, r, h⟩ : ∃ p q r : ℝ, u x = su2Mat p q r := ⟨_, _, _, eq_su2Mat_of_mem hu⟩
  have hne : ¬ (p = 0 ∧ q = 0 ∧ r = 0) := fun hh => h0 (h.trans (su2Mat_eq_zero_iff.mpr hh))
  have hpos : 0 < p * p + q * q + r * r := by
    by_contra hle
    apply hne
    have h1 := mul_self_nonneg p
    have h2 := mul_self_nonneg q
    have h3 := mul_self_nonneg r
    refine ⟨?_, ?_, ?_⟩ <;> nlinarith
  unfold cupForm
  rw [h, MonoidHom.one_apply, inv_one, OneMemClass.coe_one, one_mul, mul_one, su2Mat_mul]
  simp [trace_fin_two, su2Mat]
  linarith

/-- The cup product at `(x, y)` of two crossed homomorphisms, plus the cup product in the other
order, is `h (x y) - h x - h y` for `h z = B (u z, v z)`: the cup product is graded commutative
up to a coboundary. -/
theorem cupForm_add_cupForm_swap (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ) (x y : Γ) :
    cupForm ρ u v x y + cupForm ρ v u x y
      = -((u (x * y) * v (x * y)).trace).re - -((u x * v x).trace).re
        - -((u y * v y).trace).re :=
  cup_add_cup_swap ρ ((mem_cocycles_iff ρ).mp hu).2 ((mem_cocycles_iff ρ).mp hv).2 x y

/-- The rewriting of the cup product used in the source: for a crossed homomorphism `u` and any
`v`, `B (u x, ρ(x) (v y) ρ(x)⁻¹) = -B (u x⁻¹, v y)`, which is `Re tr (u x⁻¹ * v y)`. -/
theorem cupForm_eq_re_trace_inv_mul (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    {u : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hu : u ∈ cocycles ρ)
    (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) (x y : Γ) :
    cupForm ρ u v x y = ((u x⁻¹ * v y).trace).re :=
  cup_eq_trace_inv_mul ρ ((mem_cocycles_iff ρ).mp hu).2 v x y

/-- Formula (3.4) of the source: for a crossed homomorphism `u` and any `v`, the pairing is
`-∑ B (u x⁻¹, v y)` over the terms `(x, y)` of the chain, with their signs: here
`-B (u x⁻¹, v y) = Re tr (u x⁻¹ * v y)`. -/
theorem goldmanForm_eq_sum_re_trace_inv_mul {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u v = ∑ i : Fin g,
      (((u (commutatorProd a b i)⁻¹ * v (a i)).trace).re
        - ((u (commutatorProd a b i * a i * b i * (a i)⁻¹)⁻¹ * v (a i)).trace).re
        + ((u (commutatorProd a b i * a i)⁻¹ * v (b i)).trace).re
        - ((u (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹))⁻¹ * v (b i)).trace).re) := by
  unfold goldmanForm
  simp only [cupForm_eq_re_trace_inv_mul ρ hu]

/-! ### The fundamental cycle by the free differential calculus -/

/-- The Fox derivatives of the canonical relation, as in the source: in the free group on
`a 0, …, a (g - 1), b 0, …, b (g - 1)`, with `R` the product of the `g` commutators and `Cᵢ` the
product of the first `i` of them, `∂R/∂aᵢ = Cᵢ (1 - aᵢ bᵢ aᵢ⁻¹)`. -/
theorem foxDerivative_commutatorProd_inl {g : ℕ} (i : Fin g) :
    FreeGroup.foxDerivativeB (Sum.inl i) (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
          (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) i) *
        (1 - MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
          (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) *
            (FreeGroup.of (Sum.inl i))⁻¹)) :=
  SU2Rep.foxDerivative_commutatorProd_inl i

/-- The Fox derivatives of the canonical relation, as in the source:
`∂R/∂bᵢ = Cᵢ (aᵢ - aᵢ bᵢ aᵢ⁻¹ bᵢ⁻¹)`. -/
theorem foxDerivative_commutatorProd_inr {g : ℕ} (i : Fin g) :
    FreeGroup.foxDerivativeB (Sum.inr i) (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
        (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
          (fun j : Fin g => FreeGroup.of (Sum.inr j)) g)) =
      MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
          (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
            (fun j : Fin g => FreeGroup.of (Sum.inr j)) i) *
        (MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g)) (FreeGroup.of (Sum.inl i)) -
          MonoidAlgebra.of ℤ (FreeGroup (Fin g ⊕ Fin g))
            (FreeGroup.of (Sum.inl i) * FreeGroup.of (Sum.inr i) * (FreeGroup.of (Sum.inl i))⁻¹ *
              (FreeGroup.of (Sum.inr i))⁻¹)) :=
  SU2Rep.foxDerivative_commutatorProd_inr i

/-- The pairing is the cup product evaluated on the fundamental cycle
`∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` of the source, with the Fox derivatives of the library: the sum
over `i` of the additive extension of `x ↦ B (u x, ρ(x) (v (a i)) ρ(x)⁻¹)` to the group ring of
`Γ`, applied to the image of `∂R/∂aᵢ` under the homomorphism of the free group to `Γ` that sends
the generators to the `a j` and `b j`, plus the same with `b i` and `∂R/∂bᵢ`. -/
theorem goldmanForm_eq_sum_foxRow {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u v = ∑ i : Fin g,
      (Finsupp.linearCombination ℤ (fun x => cupForm ρ u v x (a i))
          (Alexander.foxRow (FreeGroup.lift (Sum.elim a b))
            (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) (Sum.inl i)).coeff
        + Finsupp.linearCombination ℤ (fun x => cupForm ρ u v x (b i))
          (Alexander.foxRow (FreeGroup.lift (Sum.elim a b))
            (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) (Sum.inr i)).coeff) :=
  SU2Rep.goldmanForm_eq_sum_foxRow a b ρ u v

/-! ### The pairing is bilinear -/

/-- Additive in the first function. -/
theorem goldmanForm_add_left {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u u' v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ (u + u') v = goldmanForm a b ρ u v + goldmanForm a b ρ u' v :=
  (goldmanFormBilin a b ρ).map_add₂ u u' v

/-- Additive in the second function. -/
theorem goldmanForm_add_right {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v v' : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u (v + v') = goldmanForm a b ρ u v + goldmanForm a b ρ u v' :=
  (goldmanFormBilin a b ρ u).map_add v v'

/-- Homogeneous over the reals in the first function. -/
theorem goldmanForm_smul_left {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (t : ℝ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ (t • u) v = t * goldmanForm a b ρ u v :=
  (goldmanFormBilin a b ρ).map_smul₂ t u v

/-- Homogeneous over the reals in the second function. -/
theorem goldmanForm_smul_right {g : ℕ} (a b : Fin g → Γ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (t : ℝ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u (t • v) = t * goldmanForm a b ρ u v :=
  (goldmanFormBilin a b ρ u).map_smul t v

/-! ### On crossed homomorphisms the pairing passes to cohomology and is alternating -/

/-- When the product of the commutators is `1`, the pairing of two crossed homomorphisms changes
sign when they are exchanged. -/
theorem goldmanForm_antisymm {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u v : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (hv : v ∈ cocycles ρ) :
    goldmanForm a b ρ u v = -goldmanForm a b ρ v u :=
  foxSum_cup_antisymm ρ a b hR ((mem_cocycles_iff ρ).mp hu).2 ((mem_cocycles_iff ρ).mp hv).2

/-- When the product of the commutators is `1`, the pairing of a crossed homomorphism with
itself vanishes. -/
theorem goldmanForm_self {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) : goldmanForm a b ρ u u = 0 := by
  have h := goldmanForm_antisymm a b hR ρ hu hu
  linarith

/-- When the product of the commutators is `1`, the pairing of a principal crossed homomorphism
`γ ↦ ρ(γ) X ρ(γ)⁻¹ - X` with a crossed homomorphism vanishes. -/
theorem goldmanForm_coboundaryMap_left {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ)
    {v : Γ → Matrix (Fin 2) (Fin 2) ℂ} (hv : v ∈ cocycles ρ) :
    goldmanForm a b ρ (coboundaryMap ρ X) v = 0 :=
  foxSum_cup_coboundary_left ρ a b hR X ((mem_cocycles_iff ρ).mp hv).2

/-- When the product of the commutators is `1`, the pairing of a crossed homomorphism with a
principal crossed homomorphism vanishes. -/
theorem goldmanForm_coboundaryMap_right {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b ρ u (coboundaryMap ρ X) = 0 := by
  have h1 : goldmanForm a b ρ u (coboundaryMap ρ X)
      = -goldmanForm a b ρ (coboundaryMap ρ X) u :=
    foxSum_cup_antisymm ρ a b hR ((mem_cocycles_iff ρ).mp hu).2 (coboundary_mul ρ X)
  rw [h1, goldmanForm_coboundaryMap_left a b hR ρ X hu, neg_zero]

/-- When the product of the commutators is `1`, the pairing of two crossed homomorphisms depends
only on their classes modulo principal crossed homomorphisms: it is a pairing on the first
cohomology of `Γ` with coefficients in `su(2)` twisted by `Ad ρ`. -/
theorem goldmanForm_eq_of_sub_mem_coboundaries {g : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u u' v v' : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (hu : u ∈ cocycles ρ) (hv' : v' ∈ cocycles ρ)
    (huu' : u' - u ∈ coboundaries ρ) (hvv' : v' - v ∈ coboundaries ρ) :
    goldmanForm a b ρ u' v' = goldmanForm a b ρ u v := by
  obtain ⟨X, -, hX⟩ := huu'
  obtain ⟨Y, -, hY⟩ := hvv'
  have e1 : u' = u + coboundaryMap ρ X := by rw [hX]; abel
  have e2 : v = v' + (-1 : ℝ) • coboundaryMap ρ Y := by rw [hY]; module
  rw [e1, goldmanForm_add_left, goldmanForm_coboundaryMap_left a b hR ρ X hv', add_zero,
    e2, goldmanForm_add_right, goldmanForm_smul_right,
    goldmanForm_coboundaryMap_right a b hR ρ hu Y, mul_zero, add_zero]

/-! ### Invariance under conjugation -/

/-- The pairing does not change when the representation and the two functions are conjugated by
the same element of `SU(2)`. -/
theorem goldmanForm_conj {g : ℕ} (a b : Fin g → Γ) (A : specialUnitaryGroup (Fin 2) ℂ)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm a b (conj A ρ) (fun γ => A.1 * u γ * (A⁻¹).1) (fun γ => A.1 * v γ * (A⁻¹).1)
      = goldmanForm a b ρ u v := by
  rw [goldmanForm_eq_foxSum, goldmanForm_eq_foxSum]
  exact foxSum_congr a b fun x y => cup_conj ρ A u v x y

/-! ### Values -/

/-- For the trivial representation the crossed homomorphisms are the functions additive on
products, and the pairing is the intersection form of the surface with values in the trace form:
the sum over the handles of `B (u aᵢ, v bᵢ) - B (u bᵢ, v aᵢ)`. -/
theorem goldmanForm_one {g : ℕ} (a b : Fin g → Γ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) (hu : ∀ x y : Γ, u (x * y) = u x + u y) :
    goldmanForm a b (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) u v
      = ∑ i : Fin g, (-((u (a i) * v (b i)).trace).re - -((u (b i) * v (a i)).trace).re) := by
  rw [goldmanForm_eq_foxSum, ← foxSum_of_additive a b v hu]
  refine foxSum_congr a b fun x y => ?_
  rw [MonoidHom.one_apply, inv_one, OneMemClass.coe_one, one_mul, mul_one]

/-- In genus one, for commuting `a`, `b` (the torus), the chain of the definition is
`(1, a) + (a, b) - (b, a) - (1, b)`, as in the source, for all functions `u`, `v`. -/
theorem goldmanForm_genus_one_of_commute (a b : Γ) (hab : a * b = b * a)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : Γ → Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ρ u v
      = cupForm ρ u v 1 a + cupForm ρ u v a b - cupForm ρ u v b a - cupForm ρ u v 1 b := by
  have e1 : a * b * a⁻¹ = b := by rw [hab, mul_inv_cancel_right]
  simp only [goldmanForm, Fin.sum_univ_one, Fin.val_zero, commutatorProd_zero, one_mul, e1,
    mul_inv_cancel]
  ring

/-- In genus one, for commuting `a`, `b` (the torus), the pairing of two crossed homomorphisms
is `B (u a, ρ(a) (v b) ρ(a)⁻¹) - B (u b, ρ(b) (v a) ρ(b)⁻¹)`. -/
theorem goldmanForm_genus_one (a b : Γ) (hab : a * b = b * a)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) {u : Γ → Matrix (Fin 2) (Fin 2) ℂ}
    (v : Γ → Matrix (Fin 2) (Fin 2) ℂ) (hu : u ∈ cocycles ρ) :
    goldmanForm (fun _ : Fin 1 => a) (fun _ : Fin 1 => b) ρ u v
      = cupForm ρ u v a b - cupForm ρ u v b a := by
  have h1 : u 1 = 0 := cocycle_one ρ hu
  have e1 : a * b * a⁻¹ = b := by rw [hab, mul_inv_cancel_right]
  simp only [goldmanForm, Fin.sum_univ_one, Fin.val_zero, commutatorProd_zero, one_mul, e1,
    mul_inv_cancel]
  simp only [cupForm, h1, zero_mul, trace_zero, Complex.zero_re, neg_zero]
  ring

/-! ### The torus -/

/-- The crossed homomorphism of the torus group `ℤ × ℤ`, for the trivial representation, with
values `X` and `Y` on the two generators: `(m, n) ↦ m X + n Y`. -/
def torusHom (X Y : Matrix (Fin 2) (Fin 2) ℂ) (γ : Multiplicative (ℤ × ℤ)) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  (Multiplicative.toAdd γ).1 • X + (Multiplicative.toAdd γ).2 • Y

/-- `torusHom X Y` is additive on products. -/
theorem torusHom_mul (X Y : Matrix (Fin 2) (Fin 2) ℂ) (γ δ : Multiplicative (ℤ × ℤ)) :
    torusHom X Y (γ * δ) = torusHom X Y γ + torusHom X Y δ := by
  simp only [torusHom, toAdd_mul, Prod.fst_add, Prod.snd_add, add_smul]
  abel

/-- For `X`, `Y` in `su(2)` the function `torusHom X Y` is a crossed homomorphism for the trivial
representation. -/
theorem torusHom_mem_cocycles {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2) :
    torusHom X Y ∈ cocycles (1 : Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ) := by
  refine (mem_cocycles_iff _).mpr ⟨fun γ => ?_, fun γ δ => ?_⟩
  · exact su2.add_mem (su2.smul_of_tower_mem _ hX) (su2.smul_of_tower_mem _ hY)
  · rw [torusHom_mul, MonoidHom.one_apply, inv_one, OneMemClass.coe_one, one_mul, mul_one]

/-- On the torus, with the generators `(1, 0)` and `(0, 1)` and the trivial representation, the
pairing of `(m, n) ↦ m X + n Y` and `(m, n) ↦ m X' + n Y'` is `B (X, Y') - B (Y, X')`. -/
theorem goldmanForm_torus (X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ) :
    goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) 1 (torusHom X Y)
        (torusHom X' Y')
      = -((X * Y').trace).re - -((Y * X').trace).re := by
  rw [goldmanForm_one _ _ _ (torusHom_mul X Y)]
  simp [torusHom]

/-- A value: with `D = diag(i, -i)`, the pairing of `(m, n) ↦ m D` with `(m, n) ↦ n D` on the
torus is `2`. -/
theorem goldmanForm_torus_diag :
    goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) 1
        (torusHom !![I, 0; 0, -I] 0) (torusHom 0 !![I, 0; 0, -I]) = 2 := by
  rw [goldmanForm_torus]
  simp [trace_fin_two]
  norm_num

/-- A value: in the other order the pairing is `-2`. -/
theorem goldmanForm_torus_diag_swap :
    goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) 1
        (torusHom 0 !![I, 0; 0, -I]) (torusHom !![I, 0; 0, -I] 0) = -2 := by
  rw [goldmanForm_torus]
  simp [trace_fin_two]
  norm_num

/-- The pairing is not degenerate on the torus: a nonzero crossed homomorphism
`(m, n) ↦ m X + n Y` with values in `su(2)` pairs positively with `(m, n) ↦ -m Y + n X`. -/
theorem goldmanForm_torus_pos {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2)
    (h : X ≠ 0 ∨ Y ≠ 0) :
    0 < goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) 1 (torusHom X Y)
        (torusHom (-Y) X) := by
  rw [goldmanForm_torus]
  have key : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, Z ∈ su2 → 0 ≤ -((Z * Z).trace).re ∧
      (Z ≠ 0 → 0 < -((Z * Z).trace).re) := by
    intro Z hZ
    by_cases hZ0 : Z = 0
    · subst hZ0
      simp
    · have := cupForm_one_self_pos (Γ := Multiplicative ℤ) (fun _ => Z) 1 hZ hZ0
      unfold cupForm at this
      rw [MonoidHom.one_apply, inv_one, OneMemClass.coe_one, one_mul, mul_one] at this
      exact ⟨this.le, fun _ => this⟩
  rw [mul_neg, trace_neg, Complex.neg_re]
  rcases h with h | h
  · have h1 := (key X hX).2 h
    have h2 := (key Y hY).1
    linarith
  · have h1 := (key X hX).1
    have h2 := (key Y hY).2 h
    linarith

/-- Off the crossed homomorphisms the pairing is not alternating: on the torus, with the trivial
representation, the function with value `D = diag(i, -i)` at `1` and at the first generator and
`0` elsewhere, which is not a crossed homomorphism, has pairing `2` with itself. -/
theorem goldmanForm_self_of_not_cocycle :
    goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) 1
        (fun γ => if γ = 1 ∨ γ = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) then !![I, 0; 0, -I]
          else 0)
        (fun γ => if γ = 1 ∨ γ = Multiplicative.ofAdd ((1, 0) : ℤ × ℤ) then !![I, 0; 0, -I]
          else 0)
      = 2 := by
  have hb1 : ¬ (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) = 1) := by decide
  have hba : ¬ (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ) =
      Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) := by decide
  rw [goldmanForm_genus_one_of_commute _ _ (mul_comm _ _)]
  simp only [cupForm, MonoidHom.one_apply, inv_one, OneMemClass.coe_one, one_mul, mul_one, hb1,
    hba, or_self, if_false, mul_zero, zero_mul, trace_zero, Complex.zero_re, neg_zero, true_or,
    or_true, if_true]
  simp [trace_fin_two]
  norm_num

/-- The rotation of angle `θ`, an element of `SU(2)`: the matrix with rows `(cos θ, sin θ)` and
`(-sin θ, cos θ)`. -/
noncomputable def rotation (θ : ℝ) : specialUnitaryGroup (Fin 2) ℂ :=
  ⟨!![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)],
    coe_su2Rotation θ ▸ (su2Rotation θ).2⟩

/-- `rotation θ` is the element `su2Rotation θ` of the lemma files. -/
theorem rotation_eq_su2Rotation (θ : ℝ) : rotation θ = su2Rotation θ :=
  Subtype.ext (coe_su2Rotation θ).symm

/-- The representation of the torus group `ℤ × ℤ` in `SU(2)` that sends the first generator to
the rotation of angle `π / 2`, with rows `(0, 1)` and `(-1, 0)`, and the second generator to
`1`. -/
noncomputable def torusRep : Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ :=
  (zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (rotation (Real.pi / 2))).comp
    (AddMonoidHom.fst ℤ ℤ).toMultiplicative

/-- The values of `torusRep` at the identity and the two generators. -/
theorem torusRep_apply :
    (torusRep 1).1 = 1 ∧
      (torusRep (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))).1 = !![0, 1; -1, 0] ∧
      (torusRep (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ))).1 = 1 := by
  refine ⟨by simp, ?_, ?_⟩
  · simp [torusRep, rotation]
  · simp [torusRep]

/-- A value where the action of `Γ` on the coefficients matters: on the torus, with the
representation `torusRep`, the constant functions with value `D = diag(i, -i)` have pairing `-4`;
the four terms of the chain contribute `2 - 2 - 2 - 2`, the second one through
`ρ(a) D ρ(a)⁻¹ = -D`. -/
theorem goldmanForm_torusRep_const :
    goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) torusRep
        (fun _ => !![I, 0; 0, -I]) (fun _ => !![I, 0; 0, -I]) = -4 := by
  obtain ⟨-, ha, hb⟩ := torusRep_apply
  have hai : (torusRep (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)))⁻¹.1 = !![0, -1; 1, 0] := by
    rw [coe_inv, ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [star_apply]
  have hbi : (torusRep (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))⁻¹.1 = 1 := by
    rw [coe_inv, hb, star_one]
  rw [goldmanForm_genus_one_of_commute _ _ (mul_comm _ _)]
  simp only [cupForm, ha, hb, hai, hbi, map_one, inv_one, OneMemClass.coe_one, one_mul, mul_one]
  simp [trace_fin_two]
  norm_num

/-! ### Standard generators -/

/-- The generators `(1, 0)` and `(0, 1)` of the torus group `ℤ × ℤ` are standard generators of
genus one: the torus group is presented by two generators and their commutator. -/
theorem isStandardGenerators_torus :
    IsStandardGenerators (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
      (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) :=
  torus_presentation

/-- Standard generators generate the group, and the product of their commutators is `1`. -/
theorem IsStandardGenerators.closure_eq_top_and_commutatorProd_eq_one {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) :
    Subgroup.closure (Set.range a ∪ Set.range b) = ⊤ ∧ commutatorProd a b g = 1 :=
  ⟨hab.closure_eq_top, hab.commutatorProd_eq_one⟩

/-- Something that fails: generating the group with product of commutators `1` is not enough.
In the group with one element the two families with value `1` generate and their commutator is
`1`, but they are not standard generators of genus one: the group is not the torus group. -/
theorem not_isStandardGenerators_punit :
    ¬ IsStandardGenerators (fun _ : Fin 1 => (1 : Multiplicative PUnit.{1})) (fun _ => 1) := by
  intro h
  have hmem : FreeGroup.of (Sum.inl 0 : Fin 1 ⊕ Fin 1) ∈
      (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => (1 : Multiplicative PUnit.{1}))
        (fun _ => 1))).ker := Subsingleton.elim _ _
  rw [h.2] at hmem
  have hle : Subgroup.normalClosure
      {commutatorProd (fun j : Fin 1 => FreeGroup.of (Sum.inl j : Fin 1 ⊕ Fin 1))
        (fun j : Fin 1 => FreeGroup.of (Sum.inr j)) 1} ≤
      (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))).ker :=
    isStandardGenerators_torus.2.ge
  have h1 := hle hmem
  rw [MonoidHom.mem_ker, FreeGroup.lift_apply_of] at h1
  exact absurd (congrArg (fun γ => (Multiplicative.toAdd γ).1) h1) (by simp)

/-- Something that has no symplectic volume, although it has generators with the surface
relation: in the group with one element the two families with value `1` generate the group and
their commutator is `1`, but the group is not the torus group, it has no standard generators of
genus one, and no measure on its irreducible locus is a symplectic volume of genus one. -/
theorem not_isSymplecticVolume_one_punit
    [MeasurableSpace ↥(irreducibleLocus (Multiplicative PUnit.{1}))]
    [BorelSpace ↥(irreducibleLocus (Multiplicative PUnit.{1}))]
    (ν : MeasureTheory.Measure ↥(irreducibleLocus (Multiplicative PUnit.{1}))) :
    (Subgroup.closure (Set.range (fun _ : Fin 1 => (1 : Multiplicative PUnit.{1})) ∪
        Set.range (fun _ : Fin 1 => (1 : Multiplicative PUnit.{1}))) = ⊤ ∧
      commutatorProd (fun _ : Fin 1 => (1 : Multiplicative PUnit.{1})) (fun _ => 1) 1 = 1) ∧
      ¬ IsSymplecticVolume 1 ν := by
  refine ⟨⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩, ?_⟩
  rintro ⟨⟨a, b, hab⟩, -⟩
  have ha : a = fun _ => 1 := Subsingleton.elim _ _
  have hb : b = fun _ => 1 := Subsingleton.elim _ _
  subst ha hb
  exact not_isStandardGenerators_punit hab

/-! ### The Goldman pairing of a group with standard generators -/

/-- Formula (3.4) of the source: the pairing of two crossed homomorphisms is
`-∑ B (u x⁻¹, v y)` over the terms `(x, y)` of the fundamental cycle, with their signs: here
`-B (u x⁻¹, v y) = Re tr (u x⁻¹ * v y)`. -/
theorem goldmanPairing_eq_sum_re_trace_inv_mul {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : cocycles ρ) :
    goldmanPairing hab ρ u v = ∑ i : Fin g,
      (((u.1 (commutatorProd a b i)⁻¹ * v.1 (a i)).trace).re
        - ((u.1 (commutatorProd a b i * a i * b i * (a i)⁻¹)⁻¹ * v.1 (a i)).trace).re
        + ((u.1 (commutatorProd a b i * a i)⁻¹ * v.1 (b i)).trace).re
        - ((u.1 (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹))⁻¹ *
            v.1 (b i)).trace).re) :=
  goldmanForm_eq_sum_re_trace_inv_mul a b ρ u.2 v.1

/-- The pairing is the cup product evaluated on the fundamental cycle
`∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)` of the source, with the Fox derivatives of the library: the sum
over `i` of the additive extension of `x ↦ B (u x, ρ(x) (v (a i)) ρ(x)⁻¹)` to the group ring of
`Γ`, applied to the image of `∂R/∂aᵢ` under the homomorphism of the free group to `Γ` that sends
the generators to the `a j` and `b j`, plus the same with `b i` and `∂R/∂bᵢ`. -/
theorem goldmanPairing_eq_sum_foxRow {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : cocycles ρ) :
    goldmanPairing hab ρ u v = ∑ i : Fin g,
      (Finsupp.linearCombination ℤ (fun x => cupForm ρ u.1 v.1 x (a i))
          (Alexander.foxRow (FreeGroup.lift (Sum.elim a b))
            (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) (Sum.inl i)).coeff
        + Finsupp.linearCombination ℤ (fun x => cupForm ρ u.1 v.1 x (b i))
          (Alexander.foxRow (FreeGroup.lift (Sum.elim a b))
            (commutatorProd (fun j : Fin g => FreeGroup.of (Sum.inl j))
              (fun j : Fin g => FreeGroup.of (Sum.inr j)) g) (Sum.inr i)).coeff) :=
  SU2Rep.goldmanForm_eq_sum_foxRow a b ρ u.1 v.1

open scoped Manifold ContDiff in
/-- The pairing is `Goldman.cupPairing` on the chain `∑ᵢ (∂R/∂aᵢ, aᵢ) + (∂R/∂bᵢ, bᵢ)`, with
constant `1`: for a Lie group `G`, a homomorphism `ψ` to `SU(2)` and a linear map `L` of the Lie
algebra to matrices that carries `Ad k` to conjugation by `ψ k`, and `B` the form
`-Re tr (L X * L Y)`, the two pairings agree on crossed homomorphisms with `L ∘ u' = u`,
`L ∘ v' = v`. -/
theorem goldmanPairing_eq_cupPairing {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {G : Type*} [TopologicalSpace G]
    [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G]
    (ψ : G →* specialUnitaryGroup (Fin 2) ℂ)
    (L : GroupLieAlgebra 𝓘(ℝ, E) G →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ)
    (hL : ∀ k X, L (LieGroup.adRepresentation 𝓘(ℝ, E) G k X) = (ψ k).1 * L X * (ψ k)⁻¹.1)
    (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G))
    (hB : ∀ X Y, B X Y = -((L X * L Y).trace).re) (φ : Γ →* G)
    (u v : cocycles (ψ.comp φ)) (u' v' : Γ → GroupLieAlgebra 𝓘(ℝ, E) G)
    (hu : ∀ γ, L (u' γ) = u.1 γ) (hv : ∀ γ, L (v' γ) = v.1 γ) :
    goldmanPairing hab (ψ.comp φ) u v = Goldman.cupPairing 𝓘(ℝ, E) B φ
      (∑ i : Fin g,
        (Finsupp.single (commutatorProd a b i, a i) 1
          - Finsupp.single (commutatorProd a b i * a i * b i * (a i)⁻¹, a i) 1
          + Finsupp.single (commutatorProd a b i * a i, b i) 1
          - Finsupp.single
              (commutatorProd a b i * (a i * b i * (a i)⁻¹ * (b i)⁻¹), b i) 1)) u' v' := by
  have h : ∀ x y, B (u' x) (LieGroup.adRepresentation 𝓘(ℝ, E) G (φ x) (v' y)) =
      cupForm (ψ.comp φ) u.1 v.1 x y := fun x y => by
    rw [hB, hL, hu, hv]
    rfl
  have hc : ∀ c : Γ × Γ →₀ ℤ, Goldman.cupPairing 𝓘(ℝ, E) B φ c u' v' =
      Finsupp.linearCombination ℤ (fun p => cupForm (ψ.comp φ) u.1 v.1 p.1 p.2) c := fun c => by
    simp only [Goldman.cupPairing, Finsupp.linearCombination_apply, h]
  simp only [hc, map_sum, map_add, map_sub, Finsupp.linearCombination_single, one_smul]
  rfl

/-- The pairing is additive in the first crossed homomorphism. -/
theorem goldmanPairing_add_left {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u u' v : cocycles ρ) :
    goldmanPairing hab ρ (u + u') v = goldmanPairing hab ρ u v + goldmanPairing hab ρ u' v :=
  goldmanForm_add_left a b ρ u.1 u'.1 v.1

/-- The pairing is homogeneous over the reals in the first crossed homomorphism. -/
theorem goldmanPairing_smul_left {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (t : ℝ) (u v : cocycles ρ) :
    goldmanPairing hab ρ (t • u) v = t * goldmanPairing hab ρ u v :=
  goldmanForm_smul_left a b ρ t u.1 v.1

/-- The pairing is alternating: it changes sign when the two crossed homomorphisms are
exchanged. -/
theorem goldmanPairing_antisymm {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ) :
    goldmanPairing hab ρ u v = -goldmanPairing hab ρ v u :=
  goldmanForm_antisymm a b hab.prod_ofFn_eq_one ρ u.2 v.2

/-- The pairing of a crossed homomorphism with itself vanishes. -/
theorem goldmanPairing_self {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u : cocycles ρ) : goldmanPairing hab ρ u u = 0 :=
  goldmanForm_self a b hab.prod_ofFn_eq_one ρ u.2

/-- The pairing of a principal crossed homomorphism `γ ↦ ρ(γ) X ρ(γ)⁻¹ - X` with a crossed
homomorphism vanishes. -/
theorem goldmanPairing_of_mem_coboundaries {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ)
    (hu : u.1 ∈ coboundaries ρ) : goldmanPairing hab ρ u v = 0 := by
  obtain ⟨X, -, hX⟩ := hu
  have h := goldmanForm_coboundaryMap_left a b hab.prod_ofFn_eq_one ρ X v.2
  rw [hX] at h
  exact h

/-- The pairing depends only on the classes of the two crossed homomorphisms modulo the
principal ones: it is a pairing on the first cohomology of `Γ` with coefficients in `su(2)`
twisted by `Ad ρ`. -/
theorem goldmanPairing_eq_of_sub_mem_coboundaries {g : ℕ} {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u u' v v' : cocycles ρ) (huu' : (u' - u).1 ∈ coboundaries ρ)
    (hvv' : (v' - v).1 ∈ coboundaries ρ) :
    goldmanPairing hab ρ u' v' = goldmanPairing hab ρ u v :=
  goldmanForm_eq_of_sub_mem_coboundaries a b hab.prod_ofFn_eq_one ρ u.2 v'.2 huu' hvv'

/-- The pairing does not change when the representation and the two crossed homomorphisms are
conjugated by the same element `A` of `SU(2)`: `u'`, `v'` are the crossed homomorphisms
`γ ↦ A (u γ) A⁻¹`, `γ ↦ A (v γ) A⁻¹` for the conjugate representation. -/
theorem goldmanPairing_conj {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (A : specialUnitaryGroup (Fin 2) ℂ) (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (u v : cocycles ρ) (u' v' : cocycles (conj A ρ))
    (hu' : ∀ γ, u'.1 γ = A.1 * u.1 γ * (A⁻¹).1) (hv' : ∀ γ, v'.1 γ = A.1 * v.1 γ * (A⁻¹).1) :
    goldmanPairing hab (conj A ρ) u' v' = goldmanPairing hab ρ u v := by
  have h := goldmanForm_conj a b A ρ u.1 v.1
  rw [← funext hu', ← funext hv'] at h
  exact h

/-- For the trivial representation the pairing is the intersection form of the surface with
values in the trace form: the sum over the handles of `B (u aᵢ, v bᵢ) - B (u bᵢ, v aᵢ)`. -/
theorem goldmanPairing_one {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (u v : cocycles (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ)) :
    goldmanPairing hab 1 u v
      = ∑ i : Fin g, (-((u.1 (a i) * v.1 (b i)).trace).re
          - -((u.1 (b i) * v.1 (a i)).trace).re) :=
  goldmanForm_one a b v.1 fun x y => by
    have h := ((mem_cocycles_iff _).mp u.2).2 x y
    rwa [MonoidHom.one_apply, inv_one, OneMemClass.coe_one, one_mul, mul_one] at h

/-- In genus one (the torus) the pairing of two crossed homomorphisms is
`B (u a, ρ(a) (v b) ρ(a)⁻¹) - B (u b, ρ(b) (v a) ρ(b)⁻¹)`. -/
theorem goldmanPairing_genus_one {a b : Fin 1 → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ) :
    goldmanPairing hab ρ u v
      = cupForm ρ u.1 v.1 (a 0) (b 0) - cupForm ρ u.1 v.1 (b 0) (a 0) := by
  have ea : (fun _ : Fin 1 => a 0) = a := funext fun i => by rw [Subsingleton.elim i 0]
  have eb : (fun _ : Fin 1 => b 0) = b := funext fun i => by rw [Subsingleton.elim i 0]
  have h := goldmanForm_genus_one (a 0) (b 0) (hab.mul_comm_of_le_one le_rfl _ _) ρ v.1 u.2
  rw [ea, eb] at h
  exact h

/-- The crossed homomorphism `(m, n) ↦ m X + n Y` of the torus group `ℤ × ℤ`, for the trivial
representation, with values `X` and `Y` of `su(2)` on the two generators. -/
def torusCocycle {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2) :
    cocycles (1 : Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ) :=
  ⟨torusHom X Y, torusHom_mem_cocycles hX hY⟩

/-- On the torus, with the generators `(1, 0)` and `(0, 1)` and the trivial representation, the
pairing of `(m, n) ↦ m X + n Y` and `(m, n) ↦ m X' + n Y'` is `B (X, Y') - B (Y, X')`. -/
theorem goldmanPairing_torus {X Y X' Y' : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2)
    (hY : Y ∈ su2) (hX' : X' ∈ su2) (hY' : Y' ∈ su2) :
    goldmanPairing isStandardGenerators_torus 1 (torusCocycle hX hY) (torusCocycle hX' hY')
      = -((X * Y').trace).re - -((Y * X').trace).re :=
  goldmanForm_torus X Y X' Y'

/-- A value: with `D = diag(i, -i)`, the pairing of `(m, n) ↦ m D` with `(m, n) ↦ n D` on the
torus is `2`, and in the other order it is `-2`. -/
theorem goldmanPairing_torus_diag :
    goldmanPairing isStandardGenerators_torus 1 (torusCocycle diag_mem_su2 su2.zero_mem)
        (torusCocycle su2.zero_mem diag_mem_su2) = 2 ∧
      goldmanPairing isStandardGenerators_torus 1 (torusCocycle su2.zero_mem diag_mem_su2)
        (torusCocycle diag_mem_su2 su2.zero_mem) = -2 :=
  ⟨goldmanForm_torus_diag, goldmanForm_torus_diag_swap⟩

/-- The pairing is not degenerate on the torus: a nonzero crossed homomorphism
`(m, n) ↦ m X + n Y` pairs positively with `(m, n) ↦ -m Y + n X`. -/
theorem goldmanPairing_torus_pos {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2)
    (h : X ≠ 0 ∨ Y ≠ 0) :
    0 < goldmanPairing isStandardGenerators_torus 1 (torusCocycle hX hY)
      (torusCocycle (su2.neg_mem hY) hX) :=
  goldmanForm_torus_pos hX hY h

/-- The symplectic density of the pair of crossed homomorphisms `(m, n) ↦ m D`, `(m, n) ↦ n D`
of the torus, `D = diag(i, -i)`: the matrix of their pairings has rows `(0, 2)` and `(-2, 0)`,
and the density `√|det|` is `2`. -/
theorem symplecticDensity_torus :
    symplecticDensity isStandardGenerators_torus 1
      ![torusCocycle diag_mem_su2 su2.zero_mem, torusCocycle su2.zero_mem diag_mem_su2] = 2 := by
  have e : (Matrix.of fun i j : Fin 2 => goldmanPairing isStandardGenerators_torus 1
      ((![torusCocycle diag_mem_su2 su2.zero_mem, torusCocycle su2.zero_mem diag_mem_su2] :
        Fin 2 → _) i)
      ((![torusCocycle diag_mem_su2 su2.zero_mem, torusCocycle su2.zero_mem diag_mem_su2] :
        Fin 2 → _) j)) = (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [goldmanPairing_torus, trace_fin_two] <;> norm_num
  unfold symplecticDensity
  rw [e, Matrix.det_fin_two_of]
  have h4 : |(0 : ℝ) * 0 - 2 * -2| = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

/-- The density of a pair of crossed homomorphisms is the absolute value of their pairing: the
matrix of pairings has rows `(0, ω (u, v))` and `(-ω (u, v), 0)`, with determinant
`ω (u, v) ^ 2`, whose square root is `|ω (u, v)|`. -/
theorem symplecticDensity_pair {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ) :
    symplecticDensity hab ρ ![u, v] = |goldmanPairing hab ρ u v| := by
  have h00 := goldmanPairing_self hab ρ u
  have h11 := goldmanPairing_self hab ρ v
  have h10 := goldmanPairing_antisymm hab ρ v u
  unfold symplecticDensity
  rw [Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h00, h11, h10]
  rw [show (0 : ℝ) * 0 - goldmanPairing hab ρ u v * -goldmanPairing hab ρ u v
    = goldmanPairing hab ρ u v ^ 2 by ring, abs_pow, Real.sqrt_sq (abs_nonneg _)]

/-! ### The symplectic volume of a commutative group -/

/-- A commutative group with standard generators has no irreducible representation in `SU(2)`,
and every measure on its (empty) irreducible locus is a symplectic volume. -/
theorem isSymplecticVolume_of_commute {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (hc : ∀ x y : Γ, x * y = y * x) [MeasurableSpace ↥(irreducibleLocus Γ)]
    [BorelSpace ↥(irreducibleLocus Γ)] (ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)) :
    IsSymplecticVolume g ν := by
  refine ⟨⟨a, b, hab⟩, fun a' b' _ V ρ _ _ _ hirr _ _ W hWV _ => ?_⟩
  rcases W.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · simp
  · exfalso
    obtain ⟨γ, δ, hne⟩ :=
      (forall_invariant_iff_exists_not_commute (ρ x)).mp (hirr x (hWV hx))
    apply hne
    rw [← map_mul, ← map_mul, hc]

/-- The torus: every measure on the (empty) irreducible locus of the torus group `ℤ × ℤ` is a
symplectic volume of genus one. -/
theorem isSymplecticVolume_torus
    [MeasurableSpace ↥(irreducibleLocus (Multiplicative (ℤ × ℤ)))]
    [BorelSpace ↥(irreducibleLocus (Multiplicative (ℤ × ℤ)))]
    (ν : MeasureTheory.Measure ↥(irreducibleLocus (Multiplicative (ℤ × ℤ)))) :
    IsSymplecticVolume 1 ν :=
  isSymplecticVolume_of_commute isStandardGenerators_torus mul_comm ν

/-- In genus at most one a group with standard generators is commutative, so that it has no
irreducible class: a measure on its irreducible locus is a symplectic volume exactly when the
group has standard generators. -/
theorem isSymplecticVolume_iff_of_le_one {g : ℕ} (hg : g ≤ 1)
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    (ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)) :
    IsSymplecticVolume g ν ↔ ∃ a b : Fin g → Γ, IsStandardGenerators a b :=
  ⟨fun h => h.1, fun ⟨_, _, hab⟩ =>
    isSymplecticVolume_of_commute hab (hab.mul_comm_of_le_one hg) ν⟩

/-- Something that has no symplectic volume: in genus at most one, a group with an irreducible
representation in `SU(2)`; it has no standard generators. -/
theorem not_isSymplecticVolume_of_isIrreducible {g : ℕ} (hg : g ≤ 1)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (hρ : IsIrreducible ρ)
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    (ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)) : ¬ IsSymplecticVolume g ν := by
  rintro ⟨⟨a, b, hab⟩, -⟩
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).mp hρ
  exact hne (by rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one hg])

/-- The relation determines the measure of every parametrised set: two symplectic volumes agree
on the set of classes parametrised by a measurable subset of the domain of a smooth injective
family of irreducible representations. -/
theorem IsSymplecticVolume.measure_eq {g : ℕ}
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    {ν ν' : MeasureTheory.Measure ↥(irreducibleLocus Γ)}
    (h : IsSymplecticVolume g ν) (h' : IsSymplecticVolume g ν')
    {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {W : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)}
      = ν' {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} := by
  obtain ⟨a, b, hab⟩ := h.1
  exact (((isSymplecticVolume_iff g ν).mp h).2 a b hab V ρ hV hρ hirr hinj W hWV hW).trans
    (((isSymplecticVolume_iff g ν').mp h').2 a b hab V ρ hV hρ hirr hinj W hWV hW).symm

/-! ### Tangent crossed homomorphisms -/

/-- A constant family has tangent `0`. -/
theorem tangentCocycle_const {n : ℕ} (ρ₀ : Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) (γ : Γ) :
    tangentCocycle (fun _ : EuclideanSpace ℝ (Fin n) => ρ₀) x i γ = 0 := by
  unfold tangentCocycle
  have : (Matrix.of fun p q => fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin n) => (ρ₀ γ).1 p q) x
      (EuclideanSpace.single i 1)) = 0 := by
    ext p q
    simp
  rw [this, zero_mul]

/-- The derivative of a family of representations in a coordinate direction is a crossed
homomorphism into `su(2)` twisted by `Ad` of the representation at the base parameter: a tangent
vector to the space of classes of representations. -/
theorem tangentCocycle_mem_cocycles {n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n))
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) (i : Fin n) :
    tangentCocycle ρ x i ∈ cocycles (ρ x) :=
  (mem_cocycles_iff _).mpr
    ⟨fun γ => of_fderiv_mul_inv_mem_su2 (U := fun y => ρ y γ) (hρ γ) _,
      fun γ δ => of_fderiv_map_mul_inv ρ hρ _ γ δ⟩

/-- The matrix of `su2Rotation θ` is the rotation with rows `(cos θ, sin θ)` and
`(-sin θ, cos θ)`. -/
theorem coe_su2Rotation_eq (θ : ℝ) :
    (su2Rotation θ).1 =
      !![(Real.cos θ : ℂ), (Real.sin θ : ℂ); -(Real.sin θ : ℂ), (Real.cos θ : ℂ)] :=
  coe_su2Rotation θ

/-- A value: for the family of representations of `ℤ` that send the generator to the rotation of
angle the parameter, the tangent at the generator is the matrix with rows `(0, 1)` and
`(-1, 0)`, at every parameter. -/
theorem tangentCocycle_su2Rotation (x : EuclideanSpace ℝ (Fin 1)) :
    tangentCocycle (fun y : EuclideanSpace ℝ (Fin 1) =>
        zpowersHom (specialUnitaryGroup (Fin 2) ℂ) (su2Rotation (y 0))) x 0
          (Multiplicative.ofAdd 1)
      = !![0, 1; -1, 0] :=
  of_fderiv_su2Rotation_mul_inv x

/-- The family of representations of the torus group `ℤ × ℤ` in `SU(2)` parametrised by two
angles: `(m, n)` goes to the rotation of angle `m x₀ + n x₁`, so the two generators go to the
rotations of angles `x₀` and `x₁`. -/
noncomputable def torusFamily (x : EuclideanSpace ℝ (Fin 2)) :
    Multiplicative (ℤ × ℤ) →* specialUnitaryGroup (Fin 2) ℂ where
  toFun γ := rotation ((Multiplicative.toAdd γ).1 * x 0 + (Multiplicative.toAdd γ).2 * x 1)
  map_one' := by simp [rotation_eq_su2Rotation, su2Rotation_zero]
  map_mul' γ δ := by
    simp only [rotation_eq_su2Rotation]
    rw [← su2Rotation_add]
    congr 1
    simp only [toAdd_mul, Prod.fst_add, Prod.snd_add, Int.cast_add]
    ring

/-- `torusFamily` is the family `rotationFamily` of the lemma files. -/
theorem torusFamily_eq_rotationFamily : torusFamily = rotationFamily := by
  funext x
  exact MonoidHom.ext fun γ => rotation_eq_su2Rotation _

/-- The tangents of the family `torusFamily` of representations of the torus group: in the
direction of the `i`-th angle the tangent is `(m, n) ↦ m J` for `i = 0` and `(m, n) ↦ n J` for
`i = 1`, with `J` the matrix with rows `(0, 1)` and `(-1, 0)`. -/
theorem tangentCocycle_torusFamily (x : EuclideanSpace ℝ (Fin 2)) :
    tangentCocycle torusFamily x 0 = torusHom !![0, 1; -1, 0] 0 ∧
      tangentCocycle torusFamily x 1 = torusHom 0 !![0, 1; -1, 0] := by
  rw [torusFamily_eq_rotationFamily]
  constructor
  · funext γ
    have h := of_fderiv_rotationFamily_mul_inv x (EuclideanSpace.single 0 1) γ
    simp only [tangentCocycle, torusHom, h]
    simp
  · funext γ
    have h := of_fderiv_rotationFamily_mul_inv x (EuclideanSpace.single 1 1) γ
    simp only [tangentCocycle, torusHom, h]
    simp

/-- The symplectic form of the torus in angle coordinates: for the family `torusFamily` of
representations of `ℤ × ℤ`, with the generators `(1, 0)` and `(0, 1)`, the matrix of the
pairings of the tangents in the two coordinate directions is the matrix with rows `(0, 2)` and
`(-2, 0)`, at every parameter. -/
theorem goldmanForm_tangentCocycle_torusFamily (x : EuclideanSpace ℝ (Fin 2)) (i j : Fin 2) :
    goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) (torusFamily x)
        (tangentCocycle torusFamily x i) (tangentCocycle torusFamily x j) =
      (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  obtain ⟨h0, h1⟩ := tangentCocycle_torusFamily x
  have ha : torusFamily x (Multiplicative.ofAdd ((1, 0) : ℤ × ℤ)) = su2Rotation (x 0) := by
    simp [torusFamily, rotation_eq_su2Rotation]
  have hb : torusFamily x (Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) = su2Rotation (x 1) := by
    simp [torusFamily, rotation_eq_su2Rotation]
  have hJ := fun θ : ℝ => coe_su2Rotation_mul_mul_inv θ
  rw [goldmanForm_genus_one_of_commute _ _ (mul_comm _ _)]
  fin_cases i <;> fin_cases j <;>
    simp [cupForm, h0, h1, ha, hb, hJ, torusHom, trace_fin_two] <;> norm_num

/-- For `X`, `Y` in `su(2)` fixed by conjugation with every rotation, the function
`(m, n) ↦ m X + n Y` is a crossed homomorphism for every representation of the family
`torusFamily`. -/
theorem torusHom_mem_cocycles_torusFamily (x : EuclideanSpace ℝ (Fin 2))
    {X Y : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ∈ su2) (hY : Y ∈ su2)
    (hXc : ∀ θ : ℝ, (su2Rotation θ).1 * X * (su2Rotation θ)⁻¹.1 = X)
    (hYc : ∀ θ : ℝ, (su2Rotation θ).1 * Y * (su2Rotation θ)⁻¹.1 = Y) :
    torusHom X Y ∈ cocycles (torusFamily x) := by
  refine (mem_cocycles_iff _).mpr ⟨fun γ => ?_, fun γ δ => ?_⟩
  · exact su2.add_mem (su2.smul_of_tower_mem _ hX) (su2.smul_of_tower_mem _ hY)
  · have hγ : torusFamily x γ = su2Rotation
        ((Multiplicative.toAdd γ).1 * x 0 + (Multiplicative.toAdd γ).2 * x 1) :=
      rotation_eq_su2Rotation _
    rw [torusHom_mul, hγ]
    congr 1
    simp only [torusHom, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, hXc, hYc]

/-- The same value through the Goldman pairing, where the sign of the tangent matters: at every
parameter of the family `torusFamily` the tangent in the direction of the first angle is a
crossed homomorphism `τ`, the function `(m, n) ↦ n J` is a crossed homomorphism `v`, and the
pairing of `τ` with `v` is `2`. -/
theorem goldmanPairing_tangentCocycle_torusFamily (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ τ v : cocycles (torusFamily x),
      (τ : Multiplicative (ℤ × ℤ) → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle torusFamily x 0 ∧
      (v : Multiplicative (ℤ × ℤ) → Matrix (Fin 2) (Fin 2) ℂ) = torusHom 0 !![0, 1; -1, 0] ∧
      goldmanPairing isStandardGenerators_torus (torusFamily x) τ v = 2 := by
  obtain ⟨h0, h1⟩ := tangentCocycle_torusFamily x
  have hJ := fun θ : ℝ => coe_su2Rotation_mul_mul_inv θ
  have h := goldmanForm_tangentCocycle_torusFamily x 0 1
  rw [h1] at h
  refine ⟨⟨tangentCocycle torusFamily x 0, h0 ▸ torusHom_mem_cocycles_torusFamily x
    rotation_mem_su2 su2.zero_mem hJ fun θ => by simp⟩,
    ⟨torusHom 0 !![0, 1; -1, 0], torusHom_mem_cocycles_torusFamily x su2.zero_mem
      rotation_mem_su2 (fun θ => by simp) hJ⟩, rfl, rfl, ?_⟩
  exact h.trans (by simp)

/-- The symplectic density of the torus in angle coordinates: for the family `torusFamily` the
density `√|det (ω (τᵢ, τⱼ))|` is `2` at every parameter; the volume form of `ω = 2 dx₀ ∧ dx₁`
is `2 dx₀ dx₁`. -/
theorem familyDensity_torusFamily (x : EuclideanSpace ℝ (Fin 2)) :
    familyDensity (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
      (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) torusFamily x = 2 := by
  have e : (Matrix.of fun i j =>
      goldmanForm (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
        (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)) (torusFamily x)
        (tangentCocycle torusFamily x i) (tangentCocycle torusFamily x j)) =
      (!![0, 2; -2, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    exact goldmanForm_tangentCocycle_torusFamily x i j
  unfold familyDensity
  rw [e, Matrix.det_fin_two_of]
  have h4 : |(0 : ℝ) * 0 - 2 * -2| = 2 ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num)]

/-- When the product of the commutators is `1`, the matrix of pairings of the tangent crossed
homomorphisms of a differentiable family, whose determinant enters the symplectic volume, is
alternating. -/
theorem goldmanForm_tangentCocycle_antisymm {g n : ℕ} (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n))
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) (i j : Fin n) :
    goldmanForm a b (ρ x) (tangentCocycle ρ x i) (tangentCocycle ρ x j)
      = -goldmanForm a b (ρ x) (tangentCocycle ρ x j) (tangentCocycle ρ x i) :=
  goldmanForm_antisymm a b hR (ρ x) (tangentCocycle_mem_cocycles ρ x hρ i)
    (tangentCocycle_mem_cocycles ρ x hρ j)

/-- In genus at least two a symplectic volume has no atoms on parametrised classes: the class of
`ρ x`, for a parameter `x` of a smooth injective family of irreducible representations, has
measure `0`. -/
theorem IsSymplecticVolume.measure_singleton {g : ℕ} (hg : 2 ≤ g)
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)} (h : IsSymplecticVolume g ν)
    {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {x : EuclideanSpace ℝ (Fin (6 * g - 6))} (hx : x ∈ V) :
    ν {c | (c : RepSpace Γ) = RepSpace.mk (ρ x)} = 0 := by
  have : Nonempty (Fin (6 * g - 6)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨a, b, hab⟩ := h.1
  have h1 := ((isSymplecticVolume_iff g ν).mp h).2 a b hab V ρ hV hρ hirr hinj {x}
    (Set.singleton_subset_iff.mpr hx) (MeasurableSet.singleton x)
  simp only [Set.mem_singleton_iff, exists_eq_left] at h1
  rw [h1]
  exact MeasureTheory.setLIntegral_measure_zero _ _ (MeasureTheory.measure_singleton x)

/-! ### The volume does not depend on the parametrisation -/

/-- The space of parameters of a parametrisation of classes in genus `g`: the Euclidean space of
dimension `6 g - 6`. -/
abbrev ParamSpace (g : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (6 * g - 6))

/-- The chain rule for the tangent of a family: the tangent of the reparametrised family `ρ ∘ φ`
at `x` in the `i`-th direction is the sum over `k` of the `k`-th coordinate of the derivative of
`φ` at `x` in the `i`-th direction times the tangent of `ρ` at `φ x` in the `k`-th direction. -/
theorem tangentCocycle_comp {m n : ℕ}
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin m))
    (hφ : DifferentiableAt ℝ φ x)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x))
    (i : Fin m) :
    tangentCocycle (fun y => ρ (φ y)) x i =
      ∑ k, (fderiv ℝ φ x (EuclideanSpace.single i 1)) k • tangentCocycle ρ (φ x) k :=
  SU2Rep.tangentCocycle_comp ρ φ x hφ hρ i

/-- The density of a reparametrised family: it is the density of the family times the absolute
value of the determinant of the derivative of the change of parameters. -/
theorem familyDensity_comp {g n : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (x : EuclideanSpace ℝ (Fin n))
    (hφ : DifferentiableAt ℝ φ x)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x)) :
    familyDensity a b (fun y => ρ (φ y)) x =
      |(fderiv ℝ φ x).det| * familyDensity a b ρ (φ x) :=
  SU2Rep.familyDensity_comp a b ρ φ x hφ hρ

/-- The density transforms as a density: for a family `ρ` and a map `φ` of the parameter space
that is differentiable and injective on a measurable set `W`, the integral over `W` of the
density of the reparametrised family `ρ ∘ φ` is the integral over the image `φ '' W` of the
density of the family `ρ`.  So the two parametrisations prescribe the same measure for the same
set of classes. -/
theorem lintegral_familyDensity_comp {g n : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {W : Set (EuclideanSpace ℝ (Fin n))} (hW : MeasurableSet W)
    (hφ : ∀ x ∈ W, DifferentiableAt ℝ φ x) (hinj : Set.InjOn φ W)
    (hρ : ∀ x ∈ W, ∀ (γ : Γ) (p q : Fin 2),
      DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) (φ x)) :
    ∫⁻ x in W, ENNReal.ofReal (familyDensity a b (fun y => ρ (φ y)) x) =
      ∫⁻ y in φ '' W, ENNReal.ofReal (familyDensity a b ρ y) :=
  SU2Rep.lintegral_familyDensity_comp a b ρ φ hW hφ hinj hρ

/-- The symplectic volume in another parametrisation: if `ν` is the symplectic volume and
`(V, ρ)` is a parametrisation as in the definition, then for every map `φ` that is
differentiable and injective on a measurable set `W` and sends it into `V`, the measure of the
set of classes of the `ρ (φ x)`, `x ∈ W`, is the integral over `W` of the symplectic density of
the tangents `τ x i` of the family `ρ ∘ φ`. -/
theorem IsSymplecticVolume.measure_comp {g : ℕ}
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)} (h : IsSymplecticVolume g ν)
    {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {V : Set (ParamSpace g)}
    {ρ : ParamSpace g → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    (φ : ParamSpace g → ParamSpace g)
    {W : Set (ParamSpace g)} (hW : MeasurableSet W)
    (hφ : ∀ x ∈ W, DifferentiableAt ℝ φ x) (hφinj : Set.InjOn φ W) (hmaps : Set.MapsTo φ W V)
    (τ : (x : ParamSpace g) → Fin (6 * g - 6) → cocycles (ρ (φ x)))
    (hτ : ∀ x ∈ W, ∀ i, (τ x i).1 = tangentCocycle (fun y => ρ (φ y)) x i) :
    ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ (φ x))} =
      ∫⁻ x in W, ENNReal.ofReal (symplecticDensity hab (ρ (φ x)) (τ x)) := by
  rw [measure_eq_lintegral_comp a b ν ρ V
    (fun x hx γ p q => ((hρ γ p q).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp))
    (fun W' hW'V hW' => ((isSymplecticVolume_iff g ν).mp h).2 a b hab V ρ hV hρ hirr hinj W'
      hW'V hW') φ hW hφ hφinj hmaps]
  exact MeasureTheory.setLIntegral_congr_fun hW fun x hx => (congrArg ENNReal.ofReal
    (symplecticDensity_eq_familyDensity hab (fun y => ρ (φ y)) x (τ x) (hτ x hx))).symm

/-! ### The normalisation of the volume -/

/-- In an odd number of parameters the density vanishes: when the product of the commutators is
`1` the matrix of the pairings of the tangents of a differentiable family is alternating, and an
alternating matrix of odd size has determinant `0`. -/
theorem familyDensity_eq_zero_of_odd {g n : ℕ} (hn : Odd n) (a b : Fin g → Γ)
    (hR : (List.ofFn fun j : Fin g => a j * b j * (a j)⁻¹ * (b j)⁻¹).prod = 1)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n))
    (hρ : ∀ (γ : Γ) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) :
    familyDensity a b ρ x = 0 := by
  unfold familyDensity
  have hT : (Matrix.of fun i j : Fin n => goldmanForm a b (ρ x) (tangentCocycle ρ x i)
      (tangentCocycle ρ x j))ᵀ = -(Matrix.of fun i j : Fin n => goldmanForm a b (ρ x)
      (tangentCocycle ρ x i) (tangentCocycle ρ x j)) := by
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.neg_apply]
    exact goldmanForm_tangentCocycle_antisymm a b hR ρ x hρ j i
  have hdet := congrArg Matrix.det hT
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, hn.neg_one_pow] at hdet
  have h0 : (Matrix.of fun i j : Fin n => goldmanForm a b (ρ x) (tangentCocycle ρ x i)
      (tangentCocycle ρ x j)).det = 0 := by linarith
  rw [h0, abs_zero, Real.sqrt_zero]

/-- Darboux coordinates: if the parameters are paired, through a bijection `e`, so that the
matrix of the pairings of the tangents consists of blocks with rows `(0, 1)` and `(-1, 0)` along
the diagonal, `ω = ∑ₖ dx₍₀,ₖ₎ ∧ dx₍₁,ₖ₎`, then the density is `1`. -/
theorem familyDensity_of_darboux {g n m : ℕ} (a b : Fin g → Γ)
    (ρ : EuclideanSpace ℝ (Fin n) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) (e : Fin 2 × Fin m ≃ Fin n)
    (h : ∀ i j : Fin 2 × Fin m,
      goldmanForm a b (ρ x) (tangentCocycle ρ x (e i)) (tangentCocycle ρ x (e j)) =
        if i.2 = j.2 then (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i.1 j.1 else 0) :
    familyDensity a b ρ x = 1 :=
  SU2Rep.familyDensity_of_darboux a b ρ x e h

/-- In Darboux coordinates the symplectic volume is the Lebesgue measure: if the parameters are
paired, through a bijection `e`, so that the matrix of the pairings of the tangents `τ x i` of
the family consists of blocks with rows `(0, 1)` and `(-1, 0)` along the diagonal,
`ω = ∑ₖ dx₍₀,ₖ₎ ∧ dx₍₁,ₖ₎`, then the measure of a parametrised set is the volume of its set of
parameters: the volume `ωᵐ / m!` is the product of the `dx₍₀,ₖ₎ dx₍₁,ₖ₎`. -/
theorem IsSymplecticVolume.measure_of_darboux {g m : ℕ}
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)} (h : IsSymplecticVolume g ν)
    {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {V : Set (ParamSpace g)}
    {ρ : ParamSpace g → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    (τ : (x : ParamSpace g) → Fin (6 * g - 6) → cocycles (ρ x))
    (hτ : ∀ x ∈ V, ∀ i, (τ x i).1 = tangentCocycle ρ x i)
    (e : Fin 2 × Fin m ≃ Fin (6 * g - 6))
    (hD : ∀ x ∈ V, ∀ i j : Fin 2 × Fin m,
      goldmanPairing hab (ρ x) (τ x (e i)) (τ x (e j)) =
        if i.2 = j.2 then (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i.1 j.1 else 0)
    {W : Set (ParamSpace g)} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} = MeasureTheory.volume W := by
  have h1 : ∀ x ∈ W, symplecticDensity hab (ρ x) (τ x) = 1 := by
    intro x hx
    rw [symplecticDensity_eq_familyDensity hab ρ x (τ x) (hτ x (hWV hx))]
    refine SU2Rep.familyDensity_of_darboux a b ρ x e fun i j => ?_
    rw [← hτ x (hWV hx), ← hτ x (hWV hx)]
    exact hD x (hWV hx) i j
  rw [h.2 a b hab V ρ τ hV hρ hirr hinj hτ W hWV hW,
    MeasureTheory.setLIntegral_congr_fun hW (g := fun _ => 1) fun x hx => by
      rw [h1 x hx, ENNReal.ofReal_one]]
  simp

/-! ### Genus two: a chart of positive volume -/

/-- The fundamental group of the closed surface of genus two: the group with generators
`a 0, a 1, b 0, b 1` and the single relation `⁅a 0, b 0⁆ * ⁅a 1, b 1⁆ = 1`. -/
abbrev surfaceGroupTwo : Type :=
  PresentedGroup {commutatorProd (fun j : Fin 2 => FreeGroup.of (Sum.inl j : Fin 2 ⊕ Fin 2))
    (fun j : Fin 2 => FreeGroup.of (Sum.inr j : Fin 2 ⊕ Fin 2)) 2}

/-- `surfaceGroupTwo` is the group `GenusTwoGroup` of the lemma files, whose generators are
`genusTwoA j`, the class of `a j`, and `genusTwoB j`, the class of `b j`. -/
theorem surfaceGroupTwo_eq : surfaceGroupTwo = GenusTwoGroup ∧
    (∀ j, (genusTwoA j : surfaceGroupTwo) = PresentedGroup.of (Sum.inl j)) ∧
    ∀ j, (genusTwoB j : surfaceGroupTwo) = PresentedGroup.of (Sum.inr j) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

/-- The universal property of the surface group of genus two: for two families `a`, `b` of two
elements of a group whose product of commutators is `1` there is exactly one homomorphism that
sends `genusTwoA j` to `a j` and `genusTwoB j` to `b j`. -/
theorem existsUnique_surfaceGroupTwo_hom (a b : Fin 2 → Γ) (h : commutatorProd a b 2 = 1) :
    ∃! f : surfaceGroupTwo →* Γ, (∀ j, f (genusTwoA j) = a j) ∧ ∀ j, f (genusTwoB j) = b j := by
  have hrel : ∀ r ∈ ({commutatorProd (fun j : Fin 2 => FreeGroup.of (Sum.inl j : Fin 2 ⊕ Fin 2))
      (fun j : Fin 2 => FreeGroup.of (Sum.inr j : Fin 2 ⊕ Fin 2)) 2} : Set _),
      FreeGroup.lift (Sum.elim a b) r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff.1 hr, lift_commutatorProd]
    exact h
  refine ⟨PresentedGroup.toGroup hrel, ⟨fun j => ?_, fun j => ?_⟩, ?_⟩
  · exact PresentedGroup.toGroup.of hrel
  · exact PresentedGroup.toGroup.of hrel
  · rintro f ⟨ha, hb⟩
    refine PresentedGroup.ext fun x => ?_
    rcases x with j | j
    · rw [PresentedGroup.toGroup.of]
      exact ha j
    · rw [PresentedGroup.toGroup.of]
      exact hb j

/-- The generators of the surface group of genus two are standard generators of genus two. -/
theorem isStandardGenerators_genusTwo :
    IsStandardGenerators (genusTwoA : Fin 2 → surfaceGroupTwo) genusTwoB :=
  SU2Rep.isStandardGenerators_genusTwo

/-- The domain of the chart: the parameters `x = (φ₀, η, φ₁, s₀, ψ, s₁)` with
`0 < η < π / 2`, `η < φ₀, φ₁ < π - η`, `|s₀|, |s₁| < π / 2` and `0 < ψ < π / 2`. -/
theorem mem_genusTwoChartDomain_iff (x : EuclideanSpace ℝ (Fin 6)) :
    x ∈ genusTwoChartDomain ↔
      0 < x 1 ∧ x 1 < Real.pi / 2 ∧ x 1 < x 0 ∧ x 0 < Real.pi - x 1 ∧ x 1 < x 2 ∧
        x 2 < Real.pi - x 1 ∧ -(Real.pi / 2) < x 3 ∧ x 3 < Real.pi / 2 ∧ 0 < x 4 ∧
        x 4 < Real.pi / 2 ∧ -(Real.pi / 2) < x 5 ∧ x 5 < Real.pi / 2 :=
  Iff.rfl

/-- The diagonal matrix `diag (e^{iθ}, e^{-iθ})`. -/
noncomputable def diagMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (θ * I), 0; 0, exp (-(θ * I))]

/-- The rotation of angle `θ` about the axis `-cos β i + sin β j`, as a matrix: the unit
quaternion `cos θ + sin θ (-cos β i + sin β j)`. -/
noncomputable def axisMat (β θ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(Real.cos θ : ℂ) - Real.cos β * Real.sin θ * I, Real.sin β * Real.sin θ;
    -(Real.sin β * Real.sin θ), (Real.cos θ : ℂ) + Real.cos β * Real.sin θ * I]

/-- The family `genusTwoChart` on the generators, for a parameter
`x = (φ₀, η, φ₁, s₀, ψ, s₁)` of the domain: with `T θ = diag (e^{iθ}, e^{-iθ})`, `J` the matrix
with rows `(0, 1)`, `(-1, 0)`, and `R β θ` the rotation of angle `θ` about the axis
`-cos β i + sin β j`, where `cos βₖ = cot φₖ tan η`, the first handle goes to
`A₀ = T ψ (T η J R β₀ s₀) T (-ψ)`, `B₀ = T ψ (R β₀ φ₀) T (-ψ)` and the second to
`A₁ = J (T η J R β₁ s₁) J⁻¹`, `B₁ = J (R β₁ φ₁) J⁻¹`. -/
theorem coe_genusTwoChart_generators {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    (genusTwoChart x (genusTwoA 0)).1 =
        diagMat (x 4) * (diagMat (x 1) * !![0, 1; -1, 0] *
          axisMat (Real.arccos (Real.cot (x 0) * Real.tan (x 1))) (x 3)) * diagMat (-x 4) ∧
      (genusTwoChart x (genusTwoB 0)).1 =
        diagMat (x 4) * axisMat (Real.arccos (Real.cot (x 0) * Real.tan (x 1))) (x 0) *
          diagMat (-x 4) ∧
      (genusTwoChart x (genusTwoA 1)).1 =
        !![0, 1; -1, 0] * (diagMat (x 1) * !![0, 1; -1, 0] *
          axisMat (Real.arccos (Real.cot (x 2) * Real.tan (x 1))) (x 5)) * !![0, -1; 1, 0] ∧
      (genusTwoChart x (genusTwoB 1)).1 =
        !![0, 1; -1, 0] * axisMat (Real.arccos (Real.cot (x 2) * Real.tan (x 1))) (x 2) *
          !![0, -1; 1, 0] := by
  have hT : ∀ θ : ℝ, (torus θ).1 = diagMat θ := fun θ => rfl
  have hR : ∀ β θ : ℝ, (axisRot β θ).1 = axisMat β θ := fun β θ => coe_axisRot β θ
  rw [genusTwoChart_genusTwoA hx, genusTwoChart_genusTwoB hx, genusTwoChart_genusTwoA hx,
    genusTwoChart_genusTwoB hx]
  simp only [genusTwoChartA, genusTwoChartB, Matrix.cons_val_zero, Matrix.cons_val_one,
    ← torus_neg, Submonoid.coe_mul, hT, hR, coe_rotJ, coe_inv_rotJ, axisAngle, and_self]

/-- The three angle coordinates: on the domain the family sends `b 0`, `b 1` to matrices of
traces `2 cos φ₀`, `2 cos φ₁`, and the commutator of `a 0` and `b 0` to
`diag (e^{2iη}, e^{-2iη})`. -/
theorem trace_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)} (hx : x ∈ genusTwoChartDomain) :
    (genusTwoChart x (genusTwoB 0)).1.trace = 2 * Real.cos (x 0) ∧
      (genusTwoChart x (genusTwoB 1)).1.trace = 2 * Real.cos (x 2) ∧
      (genusTwoChart x (genusTwoA 0 * genusTwoB 0 * (genusTwoA 0)⁻¹ * (genusTwoB 0)⁻¹)).1 =
        diagMat (2 * x 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [genusTwoChart_genusTwoB hx, trace_su2, re_genusTwoChartB_zero]
    push_cast
    ring
  · rw [genusTwoChart_genusTwoB hx, trace_su2, re_genusTwoChartB_one]
    push_cast
    ring
  · rw [genusTwoChart_commutator hx, ← torus_add, ← two_mul]
    rfl

/-- The family is a chart: the domain is open and not empty, the matrix entries of the family
are smooth on it, its representations are irreducible, and distinct parameters give distinct
classes. -/
theorem genusTwoChart_isChart :
    IsOpen genusTwoChartDomain ∧ genusTwoChartDomain.Nonempty ∧
      (∀ (γ : surfaceGroupTwo) (p q : Fin 2),
        ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (genusTwoChart x γ).1 p q) genusTwoChartDomain) ∧
      (∀ x ∈ genusTwoChartDomain, IsIrreducible (genusTwoChart x)) ∧
      Set.InjOn (fun x => RepSpace.mk (genusTwoChart x)) genusTwoChartDomain :=
  ⟨isOpen_genusTwoChartDomain, genusTwoChartDomain_nonempty, contDiffOn_genusTwoChart,
    fun _ hx => isIrreducible_genusTwoChart hx, injOn_mk_genusTwoChart⟩

/-- The Goldman form in the coordinates of the chart: the tangents in the directions of the
twist parameters `s₀`, `ψ`, `s₁` pair with the coordinate tangents as `2 dφ₀`, `4 dη`, `2 dφ₁`:
the form is `2 ds₀ ∧ dφ₀ + 4 dψ ∧ dη + 2 ds₁ ∧ dφ₁` plus terms in `dφ₀`, `dη`, `dφ₁` only. -/
theorem goldmanForm_tangentCocycle_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (j : Fin 6) :
    goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x 3)
        (tangentCocycle genusTwoChart x j) = (if j = 0 then 2 else 0) ∧
      goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x 4)
        (tangentCocycle genusTwoChart x j) = (if j = 1 then 4 else 0) ∧
      goldmanForm genusTwoA genusTwoB (genusTwoChart x) (tangentCocycle genusTwoChart x 5)
        (tangentCocycle genusTwoChart x j) = (if j = 2 then 2 else 0) :=
  ⟨goldmanForm_genusTwoChart_three hx j, goldmanForm_genusTwoChart_four hx j,
    goldmanForm_genusTwoChart_five hx j⟩

/-- The Goldman pairing in the coordinates of the chart of genus two: for the crossed
homomorphisms `τ i`, the tangents of the chart at a parameter of the domain, the tangents in the
directions of the twist parameters `s₀`, `ψ`, `s₁` pair with the coordinate tangents as
`2 dφ₀`, `4 dη`, `2 dφ₁`: the form is `2 ds₀ ∧ dφ₀ + 4 dψ ∧ dη + 2 ds₁ ∧ dφ₁` plus terms in
`dφ₀`, `dη`, `dφ₁` only. -/
theorem goldmanPairing_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (τ : Fin 6 → cocycles (genusTwoChart x))
    (hτ : ∀ i, (τ i).1 = tangentCocycle genusTwoChart x i) (j : Fin 6) :
    goldmanPairing isStandardGenerators_genusTwo (genusTwoChart x) (τ 3) (τ j)
        = (if j = 0 then 2 else 0) ∧
      goldmanPairing isStandardGenerators_genusTwo (genusTwoChart x) (τ 4) (τ j)
        = (if j = 1 then 4 else 0) ∧
      goldmanPairing isStandardGenerators_genusTwo (genusTwoChart x) (τ 5) (τ j)
        = (if j = 2 then 2 else 0) := by
  have h := goldmanForm_tangentCocycle_genusTwoChart hx j
  rw [← hτ 3, ← hτ 4, ← hτ 5, ← hτ j] at h
  exact h

/-- The symplectic density of the tangents of the chart of genus two is `16 = 2 * 4 * 2` at
every parameter of the domain, for every system of standard generators: the volume form
`ω³ / 3!` of `ω = 2 ds₀ ∧ dφ₀ + 4 dψ ∧ dη + 2 ds₁ ∧ dφ₁ + ⋯` is `16` times the coordinate
volume. -/
theorem symplecticDensity_genusTwoChart {a b : Fin 2 → surfaceGroupTwo}
    (hab : IsStandardGenerators a b) {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (τ : Fin 6 → cocycles (genusTwoChart x))
    (hτ : ∀ i, (τ i).1 = tangentCocycle genusTwoChart x i) :
    symplecticDensity hab (genusTwoChart x) τ = 16 := by
  rw [symplecticDensity_eq_familyDensity hab genusTwoChart x τ hτ]
  exact SU2Rep.familyDensity_genusTwoChart_of_isStandardGenerators hab hx

/-- The crossed homomorphisms `τ x i` of the definition exist, so that its condition is never
void: for a symplectic volume and a parametrisation `(V, ρ)` as in the definition there are
crossed homomorphisms `τ x i` that are the tangents of the family on `V`, and the measure of the
parametrised sets is the integral of their symplectic density. -/
theorem IsSymplecticVolume.exists_tangent {g : ℕ}
    [MeasurableSpace ↥(irreducibleLocus Γ)] [BorelSpace ↥(irreducibleLocus Γ)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus Γ)} (h : IsSymplecticVolume g ν)
    {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V)
    (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V) :
    ∃ τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x),
      (∀ x ∈ V, ∀ i, (τ x i).1 = tangentCocycle ρ x i) ∧
        ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
          ν {c | ∃ x ∈ W, (c : RepSpace Γ) = RepSpace.mk (ρ x)} =
            ∫⁻ x in W, ENNReal.ofReal (symplecticDensity hab (ρ x) (τ x)) := by
  classical
  have hd : ∀ x ∈ V, ∀ (γ : Γ) (p q : Fin 2),
      DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x := fun x hx γ p q =>
    ((hρ γ p q).contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  refine ⟨fun x i => if hx : tangentCocycle ρ x i ∈ cocycles (ρ x) then ⟨_, hx⟩ else 0,
    fun x hx i => ?_, fun W hWV hW => ?_⟩
  · simp only [dif_pos (tangentCocycle_mem_cocycles ρ x (hd x hx) i)]
  · refine h.2 a b hab V ρ _ hV hρ hirr hinj (fun x hx i => ?_) W hWV hW
    simp only [dif_pos (tangentCocycle_mem_cocycles ρ x (hd x hx) i)]

/-- The symplectic density of the chart of genus two is `16 = 2 * 4 * 2` at every parameter of
the domain: the volume form `ω³ / 3!` of `ω = 2 ds₀ ∧ dφ₀ + 4 dψ ∧ dη + 2 ds₁ ∧ dφ₁ + ⋯` is
`16` times the coordinate volume. -/
theorem familyDensity_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) :
    familyDensity genusTwoA genusTwoB genusTwoChart x = 16 :=
  SU2Rep.familyDensity_genusTwoChart hx

/-- A value of the symplectic volume in genus two: a symplectic volume of the surface group of
genus two gives the set of the classes of the chart with parameter in a measurable subset `W`
of the domain the measure `16 * volume W`. -/
theorem IsSymplecticVolume.measure_genusTwoChart
    [MeasurableSpace ↥(irreducibleLocus surfaceGroupTwo)]
    [BorelSpace ↥(irreducibleLocus surfaceGroupTwo)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus surfaceGroupTwo)} (hν : IsSymplecticVolume 2 ν)
    {W : Set (EuclideanSpace ℝ (Fin 6))} (hW : W ⊆ genusTwoChartDomain)
    (hm : MeasurableSet W) :
    ν {c | ∃ x ∈ W, (c : RepSpace surfaceGroupTwo) = RepSpace.mk (genusTwoChart x)} =
      16 * MeasureTheory.volume W :=
  SU2Rep.IsSymplecticVolume.measure_genusTwoChart hν hW hm

/-- The classes of the chart have positive measure for every symplectic volume of genus two. -/
theorem IsSymplecticVolume.measure_genusTwoChart_pos
    [MeasurableSpace ↥(irreducibleLocus surfaceGroupTwo)]
    [BorelSpace ↥(irreducibleLocus surfaceGroupTwo)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus surfaceGroupTwo)} (hν : IsSymplecticVolume 2 ν) :
    0 < ν {c | ∃ x ∈ genusTwoChartDomain,
      (c : RepSpace surfaceGroupTwo) = RepSpace.mk (genusTwoChart x)} := by
  rw [SU2Rep.IsSymplecticVolume.measure_genusTwoChart hν subset_rfl
    isOpen_genusTwoChartDomain.measurableSet]
  exact ENNReal.mul_pos (by norm_num) volume_genusTwoChartDomain_pos.ne'

/-- The zero measure is not a symplectic volume of the surface group of genus two. -/
theorem not_isSymplecticVolume_zero_genusTwo
    [MeasurableSpace ↥(irreducibleLocus surfaceGroupTwo)]
    [BorelSpace ↥(irreducibleLocus surfaceGroupTwo)] :
    ¬ IsSymplecticVolume 2 (0 : MeasureTheory.Measure ↥(irreducibleLocus surfaceGroupTwo)) :=
  not_isSymplecticVolume_two_zero

/-- The normalisation is fixed: if `ν` and a multiple `c • ν` are both symplectic volumes of
the surface group of genus two, then `c = 1`. -/
theorem IsSymplecticVolume.eq_one_of_smul
    [MeasurableSpace ↥(irreducibleLocus surfaceGroupTwo)]
    [BorelSpace ↥(irreducibleLocus surfaceGroupTwo)]
    {ν : MeasureTheory.Measure ↥(irreducibleLocus surfaceGroupTwo)} (hν : IsSymplecticVolume 2 ν)
    {c : ENNReal} (hc : IsSymplecticVolume 2 (c • ν)) : c = 1 := by
  obtain ⟨x₀, hx₀⟩ := genusTwoChartDomain_nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isOpen_genusTwoChartDomain x₀ hx₀
  have h1 := SU2Rep.IsSymplecticVolume.measure_genusTwoChart hν hball Metric.isOpen_ball.measurableSet
  have h2 := SU2Rep.IsSymplecticVolume.measure_genusTwoChart hc hball Metric.isOpen_ball.measurableSet
  rw [MeasureTheory.Measure.smul_apply, h1, smul_eq_mul] at h2
  have hpos : (16 : ENNReal) * MeasureTheory.volume (Metric.ball x₀ r) ≠ 0 :=
    (ENNReal.mul_pos (by norm_num) (Metric.measure_ball_pos _ x₀ hr).ne').ne'
  have hfin : (16 : ENNReal) * MeasureTheory.volume (Metric.ball x₀ r) ≠ ⊤ :=
    ENNReal.mul_ne_top (by norm_num) MeasureTheory.measure_ball_lt_top.ne
  exact (ENNReal.mul_eq_right hpos hfin).1 h2

/-! ### The system of standard generators is immaterial -/

/-- The universal property of the surface group of genus `g`, the group `SurfaceGroup g` with
generators `surfaceA j`, `surfaceB j` and the single relation that the product of their
commutators is `1`: for two families `a`, `b` of `g` elements of a group whose product of
commutators is `1` there is exactly one homomorphism that sends `surfaceA j` to `a j` and
`surfaceB j` to `b j`.  For `g = 2` it is the group `surfaceGroupTwo` with the generators
`genusTwoA`, `genusTwoB`. -/
theorem existsUnique_surfaceGroup_hom {g : ℕ} (a b : Fin g → Γ) (h : commutatorProd a b g = 1) :
    (∃! f : SurfaceGroup g →* Γ, (∀ j, f (surfaceA j) = a j) ∧ ∀ j, f (surfaceB j) = b j) ∧
      SurfaceGroup 2 = surfaceGroupTwo ∧ (surfaceA : Fin 2 → SurfaceGroup 2) = genusTwoA ∧
      (surfaceB : Fin 2 → SurfaceGroup 2) = genusTwoB := by
  refine ⟨?_, rfl, rfl, rfl⟩
  obtain ⟨f, ha, hb⟩ := exists_surfaceGroup_hom a b h
  exact ⟨f, ⟨ha, hb⟩, fun f' hf' => surfaceGroup_hom_ext
    (fun j => (hf'.1 j).trans (ha j).symm) (fun j => (hf'.2 j).trans (hb j).symm)⟩

/-- For the surface group of any genus the Goldman pairings formed with an arbitrary system of
standard generators and with the generators of the presentation agree up to a sign `±1` that
depends on the system only (the two orientations of the surface). -/
theorem exists_sign_goldmanPairing_surfaceGroup {g : ℕ} {a b : Fin g → SurfaceGroup g}
    (hab : IsStandardGenerators a b) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ (ρ : SurfaceGroup g →* specialUnitaryGroup (Fin 2) ℂ) (u v : cocycles ρ),
        goldmanPairing hab ρ u v = ε * goldmanPairing isStandardGenerators_surface ρ u v := by
  obtain ⟨ε, hε, h⟩ := exists_sign_goldmanForm a b hab
  exact ⟨ε, hε, fun ρ u v => h ρ u.1 v.1 ((mem_cocycles_iff ρ).mp u.2).2
    ((mem_cocycles_iff ρ).mp v.2).2⟩

/-- The symplectic density of a family of representations of the surface group is the same for
every system of standard generators, at a parameter where the matrix entries of the family are
differentiable. -/
theorem familyDensity_surfaceGroup_eq {g n : ℕ} (a b : Fin g → SurfaceGroup g)
    (hab : IsStandardGenerators a b)
    (ρ : EuclideanSpace ℝ (Fin n) → SurfaceGroup g →* specialUnitaryGroup (Fin 2) ℂ)
    {x : EuclideanSpace ℝ (Fin n)}
    (hρ : ∀ (γ : SurfaceGroup g) (p q : Fin 2), DifferentiableAt ℝ (fun y => (ρ y γ).1 p q) x) :
    familyDensity a b ρ x = familyDensity surfaceA surfaceB ρ x :=
  familyDensity_eq_of_isStandardGenerators a b hab ρ hρ

/-- The quantifier over the systems of standard generators is harmless: on the surface group of
genus `g` a measure is a symplectic volume if and only if it has the required density for the
generators of the presentation. -/
theorem isSymplecticVolume_surfaceGroup_iff {g : ℕ}
    [MeasurableSpace ↥(irreducibleLocus (SurfaceGroup g))]
    [BorelSpace ↥(irreducibleLocus (SurfaceGroup g))]
    (ν : MeasureTheory.Measure ↥(irreducibleLocus (SurfaceGroup g))) :
    IsSymplecticVolume g ν ↔
      ∀ (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
        (ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → SurfaceGroup g →*
          specialUnitaryGroup (Fin 2) ℂ)
        (τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x)),
        IsOpen V →
        (∀ (γ : SurfaceGroup g) (p q : Fin 2),
          ContDiffOn ℝ (⊤ : ℕ∞) (fun x => (ρ x γ).1 p q) V) →
        (∀ x ∈ V, IsIrreducible (ρ x)) →
        Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
        (∀ x ∈ V, ∀ i, (τ x i).1 = tangentCocycle ρ x i) →
        ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
          ν {c | ∃ x ∈ W, (c : RepSpace (SurfaceGroup g)) = RepSpace.mk (ρ x)} =
            ∫⁻ x in W, ENNReal.ofReal
              (symplecticDensity isStandardGenerators_surface (ρ x) (τ x)) := by
  constructor
  · intro h
    exact h.2 surfaceA surfaceB isStandardGenerators_surface
  · intro h
    refine ⟨⟨surfaceA, surfaceB, isStandardGenerators_surface⟩, ?_⟩
    intro a b hab V ρ τ hV hs hi hinj hτ W hW hm
    rw [h V ρ τ hV hs hi hinj hτ W hW hm]
    refine MeasureTheory.setLIntegral_congr_fun hm fun x hx => ?_
    rw [symplecticDensity_eq_familyDensity isStandardGenerators_surface ρ x (τ x) (hτ x (hW hx)),
      symplecticDensity_eq_familyDensity hab ρ x (τ x) (hτ x (hW hx)),
      familyDensity_eq_of_isStandardGenerators a b hab ρ fun γ p q =>
        ((hs γ p q).contDiffAt (hV.mem_nhds (hW hx))).differentiableAt (by simp)]

/-- The density of the chart of genus two is `16` for every system of standard generators of the
surface group of genus two. -/
theorem familyDensity_genusTwoChart_of_isStandardGenerators {a b : Fin 2 → surfaceGroupTwo}
    (hab : IsStandardGenerators a b) {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) : familyDensity a b genusTwoChart x = 16 :=
  SU2Rep.familyDensity_genusTwoChart_of_isStandardGenerators hab hx

end SU2Rep.SymplecticVolumeSanity
