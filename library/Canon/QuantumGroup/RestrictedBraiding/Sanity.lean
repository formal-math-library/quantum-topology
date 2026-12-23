import Canon.QuantumGroup.RestrictedBraiding
import Canon.Lemmas.QuantumGroup.NaturalModule
import Canon.Lemmas.QuantumGroup.NaturalModuleWord
import Canon.Lemmas.QuantumGroup.RestrictedRMatrix
import Canon.Lemmas.Tilting.RankOneWeightProj
import Canon.Lemmas.RootSystem.RankOneWord
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.Lemmas.QuantumGroup.Sl3VectorRMatrix
import Canon.Lemmas.QuantumGroup.Sl3DualRMatrix
import Canon.Lemmas.Tilting.WeylRankOneRMatrix
import Canon.Lemmas.Tilting.RankOneBraidingHom
import Canon.Lemmas.Tilting.RankOneHexagon
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Lemmas.Tilting.TwistBalanced
import Canon.Lemmas.Tilting.RankOneTwistDual
import Canon.Lemmas.QuantumGroup.RestrictedWord
import Canon.Lemmas.QuantumGroup.RestrictedCommutingWord
import Canon.Lemmas.QuantumGroup.RestrictedUqBraiding
import Canon.Lemmas.Tilting.Ribbon.Braiding
import Canon.Lemmas.Tilting.Ribbon.Braided

/-!
# Tests for the R-matrix, the braiding and the twist of modules of the restricted quantum group

The weight projections are tested on any representation: `weightProj ρ x` maps into the weight
space of `x`, it is idempotent, and when that weight space is complementary to the span of the
others it is the identity on it and kills the others.

The R-matrix, the braiding and the twist are computed on the natural module of quantum `sl₂`, the
Weyl module of highest weight `1` of the restricted quantum group of type `A₁` (`natural`), with
basis `v₀`, `v₁ = F v₀`, for every unit `s` of every commutative ring, so at every root of unity.
The tests are stated with short names for the modules and vectors they concern, declared here
beside them: `natural`, `v₀`, `v₁`, the actions `comulE` and `comulOpE` of the coproduct of `E`
and of its opposite on the tensor square, `doubled`, `u₀`, `u₁` for the datum with the
symmetrizer `2`, `weyl n`, `weylHigh n`, `weylCoord n j` for the Weyl module `V(n)`, and `vector3`,
`e₃ a`, `covector3` for the vector module of quantum `sl₃` and its dual, with `E₃ i n`, `F₃ i n`,
`K₃ μ` for the generators in type `A₂` and `comulE₃`, `comulF₃` for their coproducts acting on a
tensor product.  On the natural module of quantum `sl₂` the parameter is
`q = s ^ 2`; the R-matrix of the module with itself is diagonal on `v₀ ⊗ v₀`,
`v₀ ⊗ v₁`, `v₁ ⊗ v₁` with the values `s`, `s⁻¹`, `s`, it sends
`v₁ ⊗ v₀ ↦ s⁻¹ v₁ ⊗ v₀ + (s - s⁻³) v₀ ⊗ v₁`, and it satisfies `R Δ(E) = Δᵒᵖ(E) R`.  The word
`0` is the reduced word of the longest element; for the empty word and for the word `0 0`, which
are not, the R-matrix, the braiding and the twist are `0`.  The product formula `rMatrixAlong`
itself is computed along these two words as well: along the empty word only the diagonal factor
is left, and along the word `0 0` of two letters the formula gives
`D (1 + (q - q⁻¹) E ⊗ F) (1 + (q - q⁻¹) F ⊗ E)` with the diagonal factor `D`: the factors
stand in the order of the word, and the second one is that of the root vectors conjugated by the
braid element, `T(E) = -q F` and `T(F) = -q⁻¹ E`; so
`v₀ ⊗ v₁ ↦ s⁻¹ (1 + (q - q⁻¹)²) v₀ ⊗ v₁ + (s - s⁻³) v₁ ⊗ v₀` and `v₁ ⊗ v₀` has the same image as
along the word `0`.  The braiding of the module with itself is

`v₀ ⊗ v₀ ↦ s v₀ ⊗ v₀`, `v₀ ⊗ v₁ ↦ s⁻¹ v₁ ⊗ v₀`, `v₁ ⊗ v₀ ↦ s⁻¹ v₀ ⊗ v₁ + (s - s⁻³) v₁ ⊗ v₀`,
`v₁ ⊗ v₁ ↦ s v₁ ⊗ v₁`,

it commutes with `E ⊗ K + 1 ⊗ E`, it satisfies the Hecke relation with the eigenvalues `s` and
`-s⁻³`, and the twist is the scalar `s ^ 3 = q^(3/2)`.  Formed with the product formula along
the empty word, the braiding would not commute with `E ⊗ K + 1 ⊗ E`, and the twist would not be
a scalar: it would multiply `v₁` by `s⁻¹`.

The reduced word of the longest element is an argument of the R-matrix, of the braiding and of
the twist: along every reduced word of the longest element the R-matrix is the product formula
along that word, for every Cartan datum and all modules, and every test is stated for every such
word.  When there is one index the one-letter word is the only one; in type `A₂` there are two,
and on the vector module of quantum `sl₃` and on its dual the R-matrix, the braiding and the
twist along the one are computed to be equal to those along the other.

On the modules of the source the reduced word does not matter, in every finite type.  A lattice
module is a module of type 1 on a free module of finite rank over a domain in which `2 ≠ 0`, at
a parameter `q = s ^ D` that is not a root of unity, for instance over `ℤ[s, s⁻¹]`.  For two
lattice modules, and for all base changes of two lattice modules along a ring homomorphism,
where the image of `q` may be any root of unity, the R-matrix, the braiding and the twist along
any two reduced words of the longest element are equal; every lattice module has base changes
along every ring homomorphism.  For two orthogonal indices, the type `A₁ × A₁` with any
symmetrizers, the reduced words of the longest element are `0 1` and `1 0`, and the R-matrix,
the braiding and the twist along the two are equal on all modules over a field on which
conjugation by the braid elements fixes the identity.

Over a field, at a parameter that is not a root of unity, the R-matrix is that of the quantum
group `Uq`.  A module of the restricted quantum group with a finite basis is a matrix module of
`Uq` in which `E_i`, `F_i` and `K_μ` act as `E_i^(1)`, `F_i^(1)` and `K_μ`
(`RestrictedUq.uqMatrix`), and for two modules of type 1 the braiding `QuantumGroup.braiding` of
these modules of the quantum group, written with the product formula of Habiro and Lê, is the
exchange of the two factors followed by the matrix of the R-matrix tested here, along every
word.

The symmetrizers enter through the same module for the datum `A₁` with the symmetrizer `2`, where
the form is doubled and `q_i = q ^ 2 = s ^ 4`: there `v₀ ⊗ v₀ ↦ s² v₀ ⊗ v₀` and
`v₁ ⊗ v₀ ↦ s⁻² v₀ ⊗ v₁ + (s² - s⁻⁶) v₁ ⊗ v₀`, and the twist is the scalar `s ^ 6`.

Highest weight vectors are treated for every Cartan datum and every pair of modules: if `v` has
weight `x` and is killed by the root vectors of the word, and `u` has weight `y`, then the
R-matrix multiplies `v ⊗ u` by `q^(x, y)`, the braiding sends `v ⊗ u` to `q^(x, y) u ⊗ v`, and
the twist multiplies `v` by `q^(x, x) γ`, where `K_{2ρ} v = γ v`, so by `q^(x, x + 2ρ)`.  The
hypotheses (finitely many weights, divided powers vanishing from some degree on, braid
conjugation fixing the identity) are collected in `IsWeightVectorAlong` and
`IsHighestWeightVectorAlong`, and they are verified for the Weyl modules `V(n)` of quantum `sl₂`
of every highest weight `n`, at every unit `s`: the braiding `V(m) ⊗ V(n) → V(n) ⊗ V(m)` of two
different modules sends `v_m ⊗ e_j` to `s ^ (m (n - 2 j)) e_j ⊗ v_m` for the highest weight vector
`v_m` and the coordinate vector `e_j` of weight `n - 2 j`, and the twist of `V(n)` multiplies its
highest weight vector by `s ^ (n (n + 2)) = q^(n (n + 2) / 2)`.

The terms `E^(t) ⊗ F^(t)` with `t ≥ 2` of the formula are tested on the Weyl module `V(2)` of
quantum `sl₂`, with the coordinate vectors `e_j = F^(j) v_2`: the R-matrix sends `e_2 ⊗ e_0` to
`q⁻² e_2 ⊗ e_0 + (q - q⁻¹) e_1 ⊗ e_1 + q⁻¹ (q - q⁻¹)² (q + q⁻¹) e_0 ⊗ e_2`, `q = s ^ 2`, the last
term coming from `E^(2) ⊗ F^(2)` with the coefficient `q³ (1 - q⁻²)² [2]!`; the twist of `V(n)`
multiplies every coordinate vector `e_j` by a sum over `t ≤ j` of the coefficients of the
R-matrix with Gaussian binomial coefficients, and for `V(2)` this is the scalar `s ^ 8 = q ^ 4`
on the whole module, the three terms on `e_2` being `1`, `q² - q⁻²` and
`q (q - q⁻¹)² (q + q⁻¹)`.

The properties of a braiding and of a twist are tested on all finite-dimensional modules of
type 1 of quantum `sl₂` over a field, of characteristic zero where tensor products of modules
enter, at every unit `s`, so at every root of unity: the braiding
of `U` and `V` is a bijective homomorphism of modules `U ⊗ V → V ⊗ U`, the quantum group acting
on tensor products through the coproduct (`Hopf.tensorRep`); it is natural in both modules; it
satisfies the two hexagon identities, which give the braiding of `U ⊗ V` with `W` and of `U`
with `V ⊗ W`; and the twist is a bijective homomorphism of modules `U → U` that commutes with
every homomorphism of modules and multiplies a vector of weight `x` killed by the divided powers
of `E` by `s ^ (x (x + 2)) = q^(x (x + 2) / 2)`.  The twist satisfies the two axioms of a
ribbon twist: it is balanced, `θ_(U ⊗ V) = (θ_U ⊗ θ_V) c_(V, U) c_(U, V)`, where the twist on
the left is that of the tensor product module, and the twist of the dual module (`Hopf.dualRep`)
is the transpose of the twist, `θ_(U*) = (θ_U)*`.  In these tests `RestrictedSl₂ s` is the restricted quantum group
of type `A₁` at `q = s ^ 2` and `E₁ s t` its divided power `E^(t)`.

Rank two, where the longest element has two reduced words and `2ρ` is not a simple root, is
tested on the vector module of quantum `sl₃` (`vector3`, with basis `e₃ a`, `a = 0, 1, 2`), the
specialisation of the vector representation at `q = s ^ 3`, for every unit `s` of every
commutative ring.  The reduced words of the longest element are exactly `0, 1, 0` and `1, 0, 1`,
and every statement is made for every such word: the R-matrix along the two words is the same
element; it is `e_a ⊗ e_b ↦ s⁻¹ (q^δ_ab e_a ⊗ e_b + [b < a] (q - q⁻¹) e_b ⊗ e_a)`, the standard
R-matrix of the vector representation, the three terms `e_b ⊗ e_a` coming from the three positive
roots; the braiding is this map followed by the exchange; and the twist is the scalar
`s ^ 8 = q^(8/3) = q^(ϖ₁, ϖ₁ + 2ρ)`.  The hypotheses of the tests on highest weight vectors are
verified for this module along both words, and the general statements give the same values on
`e_0 ⊗ e_a` and on `e_0`.

On the tensor square of the vector module the factors of the three positive roots commute, so the
order of the product is tested on two different modules: the vector module and the second
fundamental module of quantum `sl₃` (`covector3`, the dual of the vector module, in which every
generator acts as the generator of the other index acts on the vector module).  There the R-matrix
along every reduced word of the longest element multiplies `e_a ⊗ e_b` by `s⁻²` for `a + b = 2`
and by `s` otherwise, adds `s⁻² (q - q⁻¹) e_0 ⊗ e_2` to the image of `e_1 ⊗ e_1` and
`s⁻² (q - q⁻¹) (e_1 ⊗ e_1 - q⁻¹ e_0 ⊗ e_2)` to the image of `e_2 ⊗ e_0`; the coefficient `-q⁻¹`
is that of the product in the order of the word (in the opposite order it would be `-q`), and the
two reduced words give the same element.  The braiding of these two modules commutes with the
generators `E_i`, `F_i` and `K_μ`, for both indices and along both words, acting on the tensor
products through the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`
(`comulE₃`, `comulF₃`), `Δ K_μ = K_μ ⊗ K_μ`.
-/

namespace QuantumGroup

namespace RestrictedBraiding

open TensorProduct Tilting

section WeightProj

variable {I : Type*} {C : CartanDatum I} {B : Type*} [CommRing B] {ζ : Bˣ}
variable {V : Type*} [AddCommGroup V] [Module B V]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V) (x : I → ℤ)

/-- When its weight space is complementary to the span of the other weight spaces, the weight
projection is the identity on its weight space and it kills the span of the others. -/
theorem weightProj_apply_of_isCompl
    (h : IsCompl (RestrictedUq.weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x},
        RestrictedUq.weightSpace ρ y)) :
    (∀ v ∈ RestrictedUq.weightSpace ρ x, RestrictedUq.weightProj ρ x v = v) ∧
      ∀ v ∈ ⨆ y : {y : I → ℤ // y ≠ x}, RestrictedUq.weightSpace ρ y,
        RestrictedUq.weightProj ρ x v = 0 := by
  refine ⟨fun v hv => RestrictedUq.weightProj_apply_of_mem ρ h hv, fun v hv => ?_⟩
  rw [RestrictedUq.weightProj, dif_pos h]
  exact (Submodule.projection_apply_eq_zero_iff h).mpr hv

/-- The weight projection vanishes when its weight space is not complementary to the span of
the others. -/
theorem weightProj_of_not_isCompl
    (h : ¬ IsCompl (RestrictedUq.weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x},
        RestrictedUq.weightSpace ρ y)) :
    RestrictedUq.weightProj ρ x = 0 := by
  rw [RestrictedUq.weightProj, dif_neg h]

/-- The weight projection maps into its weight space. -/
theorem weightProj_mem (v : V) : RestrictedUq.weightProj ρ x v ∈ RestrictedUq.weightSpace ρ x := by
  by_cases h : IsCompl (RestrictedUq.weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x},
      RestrictedUq.weightSpace ρ y)
  · rw [RestrictedUq.weightProj, dif_pos h]
    exact Submodule.projection_apply_mem h v
  · rw [weightProj_of_not_isCompl ρ x h]
    exact Submodule.zero_mem _

/-- The weight projection is idempotent. -/
theorem weightProj_mul_self : RestrictedUq.weightProj ρ x * RestrictedUq.weightProj ρ x =
    RestrictedUq.weightProj ρ x := by
  by_cases h : IsCompl (RestrictedUq.weightSpace ρ x) (⨆ y : {y : I → ℤ // y ≠ x},
      RestrictedUq.weightSpace ρ y)
  · ext v
    rw [Module.End.mul_apply]
    exact (weightProj_apply_of_isCompl ρ x h).1 _ (weightProj_mem ρ x v)
  · rw [weightProj_of_not_isCompl ρ x h, mul_zero]

end WeightProj

section Default

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*} [CommRing B]
  (s : Bˣ)
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
  (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)

/-- Along a reduced word `w` of the longest element of the Weyl group the R-matrix is the product
formula along `w`. -/
theorem rMatrix_of_isLongestWord {w : List I} (h : C.IsLongestWord w) :
    RestrictedUq.rMatrix C s ρ σ w = RestrictedUq.rMatrixAlong C s ρ σ w :=
  RestrictedUq.rMatrix_eq_rMatrixAlong s ρ σ h

/-- When the index set has one element, the one-letter word is the only reduced word of the
longest element, and the R-matrix along it is the product formula, for every pair of modules. -/
theorem rMatrix_singleton [Subsingleton I] (i : I) :
    RestrictedUq.rMatrix C s ρ σ [i] = RestrictedUq.rMatrixAlong C s ρ σ [i] :=
  RestrictedUq.rMatrix_singleton_eq_rMatrixAlong C s ρ σ i

/-- For a list that is not a reduced word of the longest element the R-matrix is `0`. -/
theorem rMatrix_of_not_isLongestWord {w : List I} (h : ¬ C.IsLongestWord w) :
    RestrictedUq.rMatrix C s ρ σ w = 0 :=
  RestrictedUq.rMatrix_of_not_isLongestWord s ρ σ h

/-- For a list that is not a reduced word of the longest element the braiding is `0`. -/
theorem braiding_of_not_isLongestWord {w : List I} (h : ¬ C.IsLongestWord w) :
    RestrictedUq.braiding C s ρ σ w = 0 := by
  rw [RestrictedUq.braiding, rMatrix_of_not_isLongestWord C s ρ σ h, map_zero,
    LinearMap.comp_zero]

/-- For a list that is not a reduced word of the longest element the twist is `0`. -/
theorem twist_of_not_isLongestWord {w : List I} (h : ¬ C.IsLongestWord w) :
    RestrictedUq.twist C s ρ w = 0 := by
  rw [RestrictedUq.twist, rMatrix_of_not_isLongestWord C s ρ ρ h, mul_zero, map_zero, map_zero]

/-- When the Weyl group is infinite there is no longest element, and the R-matrix is `0` for
every list. -/
theorem rMatrix_of_not_isFiniteType (h : ¬ C.IsFiniteType) (w : List I) :
    RestrictedUq.rMatrix C s ρ σ w = 0 :=
  rMatrix_of_not_isLongestWord C s ρ σ fun hw => h (CartanDatum.IsLongestWord.isFiniteType C hw)

end Default

section Natural

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- The natural module of quantum `sl₂` at the parameter `q = s ^ 2`: the action of the restricted
quantum group of type `A₁` on its Weyl module of highest weight `1`. -/
noncomputable abbrev natural :=
  WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1]

/-- The highest weight vector `v₀` of the natural module of quantum `sl₂`. -/
noncomputable abbrev v₀ :=
  WeylModule.highestWeightVector (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1]

/-- The vector `v₁ = F v₀` of the natural module of quantum `sl₂`. -/
noncomputable abbrev v₁ :=
  WeylModule.lowVector (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1]

/-- The action of `Δ E = E ⊗ K + 1 ⊗ E` on the tensor square of the natural module of quantum
`sl₂`. -/
noncomputable abbrev comulE :=
  TensorProduct.map
      (natural B s (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) 0 1))
      (natural B s (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1))
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0))) +
    TensorProduct.map LinearMap.id
      (natural B s (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) 0 1))

/-- The action of the opposite coproduct `Δᵒᵖ E = K ⊗ E + E ⊗ 1` on the tensor square of the
natural module of quantum `sl₂`. -/
noncomputable abbrev comulOpE :=
  TensorProduct.map
      (natural B s (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1))
        ((RootDatum.rootLattice (CartanDatum.typeA 1)).root 0)))
      (natural B s (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) 0 1)) +
    TensorProduct.map
      (natural B s (RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) 0 1))
      LinearMap.id

/-- The weight projections of the natural module are the coordinate projections. -/
theorem weightProj_natural (y : Fin 1 → ℤ) :
    RestrictedUq.weightProj (natural B s) y =
      WeylModule.naturalProj (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1))
          ![1] CartanDatum.vecOne_default y := by
  rw [RestrictedUq.weightProj, dif_pos (WeylModule.isCompl_weightSpace_natural _ B _ ![1]
      CartanDatum.vecOne_default y)]
  exact WeylModule.projection_weightSpace_natural _ B _ ![1] CartanDatum.vecOne_default y _

/-- The weight projections of the natural module on the highest weight vector `v₀`, which has
weight `1`, and on the vector `v₁ = F v₀`, which has weight `-1`. -/
theorem weightProj_natural_vectors (y : Fin 1 → ℤ) :
    RestrictedUq.weightProj (natural B s) y (v₀ B s) = (if y 0 = 1 then v₀ B s else 0) ∧
      RestrictedUq.weightProj (natural B s) y (v₁ B s) = if y 0 = -1 then v₁ B s else 0 := by
  rw [weightProj_natural]
  exact ⟨WeylModule.naturalProj_highestWeightVector _ B _ ![1] CartanDatum.vecOne_default y,
    WeylModule.naturalProj_lowVector _ B _ ![1] CartanDatum.vecOne_default y⟩

/-- The diagonal factor on two vectors of weight `1`, and on two of weight `-1`, is `s`. -/
theorem scaledWeightForm_natural_same :
    (CartanDatum.typeA 1).scaledWeightForm (fun _ => 1) (fun _ => 1) = 1 ∧
      (CartanDatum.typeA 1).scaledWeightForm (fun _ => -1) (fun _ => -1) = 1 ∧
      (CartanDatum.typeA 1).scaledWeightForm (fun _ => 1) (fun _ => -1) = -1 ∧
      (CartanDatum.typeA 1).scaledWeightForm (fun _ => -1) (fun _ => 1) = -1 := by
  simp [CartanDatum.scaledWeightForm_typeA_one]

/-- The parameter `q_i` of type `A₁` at `q = s ^ 2` is `s ^ 2`. -/
theorem parameter_natural :
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0 = s ^ (2 : ℤ) := by
  rw [CartanDatum.index_typeA_one]
  exact pow_one _

/-- The R-matrix of the natural module with itself multiplies `v₀ ⊗ v₀` by `s = q^(1/2)`. -/
theorem rMatrix_natural_hw_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0])
        (v₀ B s ⊗ₜ[B] v₀ B s) = (s : B) • (v₀ B s ⊗ₜ[B] v₀ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, WeylModule.endTensorEnd_rMatrix_natural_hw_hw,
    (scaledWeightForm_natural_same).1]
  simp

/-- The R-matrix of the natural module with itself multiplies `v₀ ⊗ v₁` by `s⁻¹`. -/
theorem rMatrix_natural_hw_low :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0])
        (v₀ B s ⊗ₜ[B] v₁ B s) = ((s⁻¹ : Bˣ) : B) • (v₀ B s ⊗ₜ[B] v₁ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, WeylModule.endTensorEnd_rMatrix_natural_hw_low,
    (scaledWeightForm_natural_same).2.2.1]
  simp

/-- The R-matrix of the natural module with itself on `v₁ ⊗ v₀`: the image is
`s⁻¹ v₁ ⊗ v₀ + (s - s⁻³) v₀ ⊗ v₁`, the term `s⁻¹ (q - q⁻¹) E v₁ ⊗ F v₀` of the root vectors
included; this is the matrix `q^(H ⊗ H / 4) (1 + (q - q⁻¹) E ⊗ F)` of quantum `sl₂`. -/
theorem rMatrix_natural_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0])
        (v₁ B s ⊗ₜ[B] v₀ B s) = ((s⁻¹ : Bˣ) : B) • (v₁ B s ⊗ₜ[B] v₀ B s) +
        ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • (v₀ B s ⊗ₜ[B] v₁ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, WeylModule.endTensorEnd_rMatrix_natural_low_hw,
    (scaledWeightForm_natural_same).2.2.1, (scaledWeightForm_natural_same).2.2.2,
    parameter_natural]
  simp
  congr 1
  have h := s.inv_mul
  linear_combination (s : B) * h

/-- The R-matrix of the natural module with itself multiplies `v₁ ⊗ v₁` by `s`. -/
theorem rMatrix_natural_low_low :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0])
        (v₁ B s ⊗ₜ[B] v₁ B s) = (s : B) • (v₁ B s ⊗ₜ[B] v₁ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, WeylModule.endTensorEnd_rMatrix_natural_low_low,
    (scaledWeightForm_natural_same).2.1]
  simp

/-- Along the empty word the R-matrix is its diagonal factor alone: on the natural module it
multiplies `v₁ ⊗ v₀` by `s⁻¹`, without the term of the root vectors. -/
theorem rMatrixAlong_nil_natural_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [])
        (v₁ B s ⊗ₜ[B] v₀ B s) = ((s⁻¹ : Bˣ) : B) • (v₁ B s ⊗ₜ[B] v₀ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hP, WeylModule.endTensorEnd_rMatrix_nil_natural_low_hw,
    (scaledWeightForm_natural_same).2.2.2]
  simp

/-- Along the word `0 0` of two letters the factors of the product formula are multiplied in the
order of the word, and the second one is built from the root vectors conjugated by the braid
element, `T(E) = -q F` and `T(F) = -q⁻¹ E` on the natural module: the formula gives
`D (1 + (q - q⁻¹) E ⊗ F) (1 + (q - q⁻¹) F ⊗ E)` with the diagonal factor `D`.  It still
multiplies `v₀ ⊗ v₀` and `v₁ ⊗ v₁` by `s`.  On `v₀ ⊗ v₁` the second factor contributes
`(q - q⁻¹) v₁ ⊗ v₀`, and the first one turns this into a multiple of `v₀ ⊗ v₁` again: the image
is `s⁻¹ (1 + (q - q⁻¹)²) v₀ ⊗ v₁ + (s - s⁻³) v₁ ⊗ v₀`; with the two factors in the other order
the square would not occur here, and without the conjugation the image would be `s⁻¹ v₀ ⊗ v₁`.
The second factor fixes `v₁ ⊗ v₀`, so that its image is the one along the word `0`,
`s⁻¹ v₁ ⊗ v₀ + (s - s⁻³) v₀ ⊗ v₁`; with the two factors in the other order the coefficient of
`v₁ ⊗ v₀` would be `s⁻¹ (1 + (q - q⁻¹)²)`, and without the conjugation the coefficient of
`v₀ ⊗ v₁` would be doubled. -/
theorem rMatrixAlong_pair_natural :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [0, 0])
          (v₀ B s ⊗ₜ[B] v₀ B s) = (s : B) • (v₀ B s ⊗ₜ[B] v₀ B s) ∧
      Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [0, 0])
          (v₀ B s ⊗ₜ[B] v₁ B s) =
        (((s⁻¹ : Bˣ) : B) * (1 + ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) ^ 2)) •
            (v₀ B s ⊗ₜ[B] v₁ B s) +
          ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • (v₁ B s ⊗ₜ[B] v₀ B s) ∧
      Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [0, 0])
          (v₁ B s ⊗ₜ[B] v₀ B s) = ((s⁻¹ : Bˣ) : B) • (v₁ B s ⊗ₜ[B] v₀ B s) +
          ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • (v₀ B s ⊗ₜ[B] v₁ B s) ∧
      Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [0, 0])
          (v₁ B s ⊗ₜ[B] v₁ B s) = (s : B) • (v₁ B s ⊗ₜ[B] v₁ B s) := by
  have hP := funext (weightProj_natural B s)
  have h := s.inv_mul
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hP,
      WeylModule.endTensorEnd_rMatrix_natural_pair_hw_hw _ B _ ![1] CartanDatum.vecOne_default,
      (scaledWeightForm_natural_same).1]
    simp
  · rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hP,
      WeylModule.endTensorEnd_rMatrix_natural_pair_hw_low _ B _ ![1] CartanDatum.vecOne_default,
      (scaledWeightForm_natural_same).2.2.1, (scaledWeightForm_natural_same).2.2.2,
      parameter_natural]
    simp
    congr 1
    linear_combination (s : B) * h
  · rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hP,
      WeylModule.endTensorEnd_rMatrix_natural_pair_low_hw _ B _ ![1] CartanDatum.vecOne_default,
      (scaledWeightForm_natural_same).2.2.1, (scaledWeightForm_natural_same).2.2.2,
      parameter_natural]
    simp
    congr 1
    linear_combination (s : B) * h
  · rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hP,
      WeylModule.endTensorEnd_rMatrix_natural_pair_low_low _ B _ ![1] CartanDatum.vecOne_default,
      (scaledWeightForm_natural_same).2.1]
    simp

/-- In type `A₁` the empty word and the word `0 0` are not reduced words of the longest element:
along them the R-matrix, the braiding and the twist of the natural module are `0`. -/
theorem rMatrix_braiding_twist_natural_not_longest :
    RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [] = 0 ∧
      RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0, 0] = 0 ∧
      RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [] = 0 ∧
      RestrictedUq.twist (CartanDatum.typeA 1) s (natural B s) [0, 0] = 0 :=
  ⟨rMatrix_of_not_isLongestWord _ s _ _ (CartanDatum.not_isLongestWord_nil _),
    rMatrix_of_not_isLongestWord _ s _ _ (CartanDatum.not_isLongestWord_cons_cons_self _ 0 []),
    braiding_of_not_isLongestWord _ s _ _ (CartanDatum.not_isLongestWord_nil _),
    twist_of_not_isLongestWord _ s _ (CartanDatum.not_isLongestWord_cons_cons_self _ 0 [])⟩

/-- The R-matrix of the natural module with itself satisfies `R Δ(E) = Δᵒᵖ(E) R` for the
coproduct `Δ E = E ⊗ K + 1 ⊗ E` and its opposite `Δᵒᵖ E = K ⊗ E + E ⊗ 1`. -/
theorem rMatrix_natural_mul_comul_E :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]) ∘ₗ
        comulE B s =
      comulOpE B s ∘ₗ
        Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
          (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]) := by
  have hv : (((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d default :
      Bˣ) : B) = (s : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => (u : B)) (parameter_natural B s)
    simpa using h
  have hv' : ((((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^
      (CartanDatum.typeA 1).d default)⁻¹ : Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_natural B s)
    simpa using h
  have h := s.inv_mul
  refine WeylModule.tmul_ext_natural _ B _ ![1] CartanDatum.vecOne_default ?_ ?_ ?_ ?_
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, WeylModule.action_E_one_highestWeightVector,
      WeylModule.action_E_one_lowVector _ B _ ![1] CartanDatum.vecOne_default,
      WeylModule.action_K_root_highestWeightVector _ B _ ![1] CartanDatum.vecOne_default,
      WeylModule.action_K_root_lowVector _ B _ ![1] CartanDatum.vecOne_default,
      rMatrix_natural_hw_hw, rMatrix_natural_hw_low, rMatrix_natural_low_hw,
      rMatrix_natural_low_low, hv, hv', TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_zero, map_add, map_smul, add_zero,
      zero_add, smul_zero, smul_add, smul_smul]
  all_goals
    match_scalars <;>
    first
    | ring1
    | linear_combination (-(s : B)) * h
    | linear_combination (((s⁻¹ : Bˣ) : B) * (((s⁻¹ : Bˣ) : B) * (s : B) + 1)) * h
    | linear_combination (-((s⁻¹ : Bˣ) : B)) * h

/-- The braiding of the natural module with itself on `v₀ ⊗ v₀`: the scalar `s = q^(1/2)`. -/
theorem braiding_natural_hw_hw :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]
        (v₀ B s ⊗ₜ[B] v₀ B s) = (s : B) • (v₀ B s ⊗ₜ[B] v₀ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_hw_hw, (scaledWeightForm_natural_same).1]
  simp

/-- The braiding of the natural module with itself on `v₀ ⊗ v₁`. -/
theorem braiding_natural_hw_low :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]
        (v₀ B s ⊗ₜ[B] v₁ B s) = ((s⁻¹ : Bˣ) : B) • (v₁ B s ⊗ₜ[B] v₀ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_hw_low, (scaledWeightForm_natural_same).2.2.1]
  simp

/-- The braiding of the natural module with itself on `v₁ ⊗ v₀`. -/
theorem braiding_natural_low_hw :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]
        (v₁ B s ⊗ₜ[B] v₀ B s) = ((s⁻¹ : Bˣ) : B) • (v₀ B s ⊗ₜ[B] v₁ B s) +
        ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • (v₁ B s ⊗ₜ[B] v₀ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_low_hw, (scaledWeightForm_natural_same).2.2.1,
    (scaledWeightForm_natural_same).2.2.2, parameter_natural]
  simp
  congr 1
  have h := s.inv_mul
  linear_combination (s : B) * h

/-- The braiding of the natural module with itself on `v₁ ⊗ v₁`. -/
theorem braiding_natural_low_low :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]
        (v₁ B s ⊗ₜ[B] v₁ B s) = (s : B) • (v₁ B s ⊗ₜ[B] v₁ B s) := by
  have hP := funext (weightProj_natural B s)
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_low_low, (scaledWeightForm_natural_same).2.1]
  simp

/-- The pivot `K_{2ρ}` multiplies the highest weight vector of the natural module by
`q = s ^ 2`. -/
theorem twoRho_natural_highestWeightVector :
    (natural B s) (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho) (v₀ B s) =
      (s : B) ^ 2 • v₀ B s := by
  rw [CartanDatum.twoRho_typeA_one,
    WeylModule.action_K_root_highestWeightVector _ B _ ![1] CartanDatum.vecOne_default]
  congr 1
  have h := congrArg (fun u : Bˣ => (u : B)) (parameter_natural B s)
  simpa using h

/-- The pivot `K_{2ρ}` multiplies the vector `F v₀` of the natural module by `q⁻¹ = s ^ (-2)`. -/
theorem twoRho_natural_lowVector :
    (natural B s) (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho) (v₁ B s) =
      ((s⁻¹ : Bˣ) : B) ^ 2 • v₁ B s := by
  rw [CartanDatum.twoRho_typeA_one,
    WeylModule.action_K_root_lowVector _ B _ ![1] CartanDatum.vecOne_default]
  congr 1
  have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_natural B s)
  simpa using h

/-- The twist of the natural module is the scalar `s ^ 3 = q^(3/2)`, the value `q^(x, x + 2ρ)`
at its highest weight. -/
theorem twist_natural :
    RestrictedUq.twist (CartanDatum.typeA 1) s (natural B s) [0] =
      (s : B) ^ 3 • (1 : Module.End B _) := by
  have hP := funext (weightProj_natural B s)
  have hv : (((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0 :
      Bˣ) : B) = (s : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => (u : B)) (parameter_natural B s)
    simpa using h
  have hv' : ((((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0)⁻¹ :
      Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_natural B s)
    simpa using h
  ext w
  rw [WeylModule.eq_smul_add_smul _ B _ ![1] CartanDatum.vecOne_default w, map_add, map_smul,
    map_smul, RestrictedUq.twist, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP,
    WeylModule.mul'_comm_rMatrix_natural_hw _ B _ ![1] CartanDatum.vecOne_default _ _ 0 _ _
      (twoRho_natural_highestWeightVector B s),
    WeylModule.mul'_comm_rMatrix_natural_low _ B _ ![1] CartanDatum.vecOne_default _ _ 0 _ _ _
      (twoRho_natural_highestWeightVector B s) (twoRho_natural_lowVector B s),
    (scaledWeightForm_natural_same).1, (scaledWeightForm_natural_same).2.1,
    (scaledWeightForm_natural_same).2.2.1, hv, hv']
  have h1 : ((s ^ (1 : ℤ) : Bˣ) : B) * (s : B) ^ 2 = (s : B) ^ 3 := by
    rw [zpow_one]
    ring
  have h2 : ((s ^ (1 : ℤ) : Bˣ) : B) * ((s⁻¹ : Bˣ) : B) ^ 2 +
      ((s ^ (-1 : ℤ) : Bˣ) : B) * ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) * (s : B) ^ 2 =
        (s : B) ^ 3 := by
    rw [zpow_one, zpow_neg_one]
    have h := s.inv_mul
    linear_combination ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 2 * (s : B)) * h
  rw [h1, h2, LinearMap.smul_apply, Module.End.one_apply, smul_add, smul_comm _ ((s : B) ^ 3),
    smul_comm _ ((s : B) ^ 3)]

/-- Along the empty word the formula of the twist is `K_{2ρ}` times the diagonal factor: on the
natural module it multiplies `v₁ = F v₀` by `s⁻¹`, while `v₀` is multiplied by `s ^ 3`. -/
theorem mul'_comm_rMatrixAlong_nil_natural_lowVector :
    LinearMap.mul' B (Module.End B _) (TensorProduct.comm B (Module.End B _) (Module.End B _)
        ((natural B s (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
            (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho) ⊗ₜ[B] 1) *
        RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) []))
        (v₁ B s) = ((s⁻¹ : Bˣ) : B) • v₁ B s := by
  have hP := funext (weightProj_natural B s)
  have hv' : ((((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0)⁻¹ :
      Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_natural B s)
    simpa using h
  have hsum := WeylModule.finsum_naturalProj (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1] CartanDatum.vecOne_default
    (fun x y => ((s ^ (CartanDatum.typeA 1).scaledWeightForm x y : Bˣ) : B))
  rw [RestrictedUq.rMatrixAlong_eq_rMatrix, hP, rMatrix_nil, hsum]
  simp only [mul_add, mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul, map_add, map_smul,
    TensorProduct.comm_tmul, LinearMap.mul'_apply, one_mul, LinearMap.add_apply,
    LinearMap.smul_apply, Module.End.mul_apply,
    WeylModule.naturalProj_one_lowVector, WeylModule.naturalProj_neg_one_lowVector,
    twoRho_natural_lowVector, map_zero, smul_zero, add_zero, zero_add,
    (scaledWeightForm_natural_same).2.1]
  rw [zpow_one]
  have h := s.mul_inv
  match_scalars
  linear_combination (((s⁻¹ : Bˣ) : B)) * h

/-- Along the empty word the formula of the twist is not the twist of the natural module, the
scalar `s ^ 3`, unless `s ^ 4 = 1`: the word must be a reduced word of the longest element. -/
theorem mul'_comm_rMatrixAlong_nil_natural_ne (hs : (s : B) ^ 4 ≠ 1) :
    LinearMap.mul' B (Module.End B _) (TensorProduct.comm B (Module.End B _) (Module.End B _)
        ((natural B s (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
            (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho) ⊗ₜ[B] 1) *
        RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [])) ≠
      (s : B) ^ 3 • (1 : Module.End B _) := by
  intro hcon
  have h1 := congrArg (fun f : Module.End B _ =>
    WeylModule.naturalCoord (CartanDatum.typeA 1) B _ ![1] CartanDatum.vecOne_default
      (f (v₁ B s)) 1) hcon
  simp only [mul'_comm_rMatrixAlong_nil_natural_lowVector, LinearMap.smul_apply,
      Module.End.one_apply, map_smul,
    WeylModule.naturalCoord_lowVector, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul,
    mul_one] at h1
  refine hs ?_
  have h := s.mul_inv
  linear_combination (-(s : B)) * h1 + h

/-- The braiding of the natural module with itself commutes with the action of `E` on the tensor
product through the coproduct `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem braiding_natural_comp_comul_E :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] ∘ₗ
        comulE B s =
      comulE B s ∘ₗ
        RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] := by
  have hv : (((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d default :
      Bˣ) : B) = (s : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => (u : B)) (parameter_natural B s)
    simpa using h
  have hv' : ((((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^
      (CartanDatum.typeA 1).d default)⁻¹ : Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_natural B s)
    simpa using h
  have h := s.inv_mul
  refine WeylModule.tmul_ext_natural _ B _ ![1] CartanDatum.vecOne_default ?_ ?_ ?_ ?_
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
      LinearMap.id_apply, WeylModule.action_E_one_highestWeightVector,
      WeylModule.action_E_one_lowVector _ B _ ![1] CartanDatum.vecOne_default,
      WeylModule.action_K_root_highestWeightVector _ B _ ![1] CartanDatum.vecOne_default,
      WeylModule.action_K_root_lowVector _ B _ ![1] CartanDatum.vecOne_default,
      braiding_natural_hw_hw, braiding_natural_hw_low, braiding_natural_low_hw,
      braiding_natural_low_low, hv, hv', TensorProduct.tmul_zero, TensorProduct.zero_tmul,
      TensorProduct.tmul_smul, map_zero, map_add, map_smul, add_zero, zero_add, smul_zero,
      smul_add, smul_smul]
  all_goals
    match_scalars <;>
    first
    | ring1
    | linear_combination (-(s : B)) * h
    | linear_combination (((s⁻¹ : Bˣ) : B) * (((s⁻¹ : Bˣ) : B) * (s : B) + 1)) * h
    | linear_combination (-((s⁻¹ : Bˣ) : B)) * h

/-- The braiding `c` of the natural module with itself satisfies the Hecke relation
`c ∘ c = (s - s⁻³) c + s⁻² 1`, that is `(c - s) (c + s⁻³) = 0`; in particular it is
invertible. -/
theorem braiding_natural_hecke :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] ∘ₗ
        RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] =
      ((s : B) - ((s⁻¹ : Bˣ) : B) ^ 3) • RestrictedUq.braiding (CartanDatum.typeA 1) s
          (natural B s) (natural B s) [0] + ((s⁻¹ : Bˣ) : B) ^ 2 • LinearMap.id := by
  have h := s.inv_mul
  refine WeylModule.tmul_ext_natural _ B _ ![1] CartanDatum.vecOne_default ?_ ?_ ?_ ?_
  all_goals
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, braiding_natural_hw_hw, braiding_natural_hw_low,
      braiding_natural_low_hw, braiding_natural_low_low, map_add, map_smul, smul_add, smul_smul]
  all_goals
    match_scalars <;>
    first
    | ring1
    | linear_combination (((s⁻¹ : Bˣ) : B) ^ 2) * h

/-- Along the empty word the formula of the braiding is the exchange of the factors after the
diagonal factor alone, and it does not commute with `Δ E = E ⊗ K + 1 ⊗ E` on the natural module
unless `s ^ 4 = 1`: the word must be a reduced word of the longest element. -/
theorem flip_rMatrixAlong_nil_comp_comul_E_ne (hs : (s : B) ^ 4 ≠ 1) :
    ((TensorProduct.comm B _ _).toLinearMap ∘ₗ
          Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
            (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s) [])) ∘ₗ
        comulE B s ≠
      comulE B s ∘ₗ
        ((TensorProduct.comm B _ _).toLinearMap ∘ₗ
          Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
            (RestrictedUq.rMatrixAlong (CartanDatum.typeA 1) s (natural B s) (natural B s)
              [])) := by
  have hv : (((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d default :
      Bˣ) : B) = (s : B) ^ 2 := by
    have h := congrArg (fun u : Bˣ => (u : B)) (parameter_natural B s)
    simpa using h
  have hP := funext (weightProj_natural B s)
  intro hcon
  have h1 := congrArg (fun f => WeylModule.naturalTensorCoord _ B _ ![1]
    CartanDatum.vecOne_default 0 0 (f (v₁ B s ⊗ₜ[B] v₀ B s))) hcon
  simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul,
    LinearMap.id_apply, WeylModule.action_E_one_highestWeightVector,
    WeylModule.action_E_one_lowVector _ B _ ![1] CartanDatum.vecOne_default,
    WeylModule.action_K_root_highestWeightVector _ B _ ![1] CartanDatum.vecOne_default,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, hv, TensorProduct.tmul_zero, add_zero, TensorProduct.tmul_smul,
    map_smul, WeylModule.endTensorEnd_rMatrix_nil_natural_hw_hw,
    WeylModule.endTensorEnd_rMatrix_nil_natural_low_hw, TensorProduct.comm_tmul,
    LinearEquiv.coe_coe, WeylModule.naturalTensorCoord_tmul,
    WeylModule.naturalCoord_highestWeightVector, (scaledWeightForm_natural_same).1,
    (scaledWeightForm_natural_same).2.2.2, TensorProduct.zero_tmul, zero_add,
    Pi.single_eq_same, mul_one, smul_eq_mul, zpow_one, zpow_neg_one] at h1
  refine hs ?_
  have h := s.mul_inv
  linear_combination (s : B) * h1 + h

end Natural

section Doubled

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- The natural module of quantum `sl₂` for the datum `A₁` with the symmetrizer `2`, where
`q_i = q ^ 2 = s ^ 4`: the Weyl module of highest weight `1`. -/
noncomputable abbrev doubled :=
  WeylModule.action CartanDatum.doubledA1 B (s ^ CartanDatum.index CartanDatum.doubledA1) ![1]

/-- The highest weight vector `u₀` of the natural module for the datum with the symmetrizer
`2`. -/
noncomputable abbrev u₀ :=
  WeylModule.highestWeightVector CartanDatum.doubledA1 B
    (s ^ CartanDatum.index CartanDatum.doubledA1) ![1]

/-- The vector `u₁ = F u₀` of the natural module for the datum with the symmetrizer `2`. -/
noncomputable abbrev u₁ :=
  WeylModule.lowVector CartanDatum.doubledA1 B (s ^ CartanDatum.index CartanDatum.doubledA1) ![1]

/-- The weight projections of the natural module of the doubled datum `A₁` are the coordinate
projections. -/
theorem weightProj_doubled (y : Fin 1 → ℤ) :
    RestrictedUq.weightProj (doubled B s) y =
      WeylModule.naturalProj CartanDatum.doubledA1 B (s ^ CartanDatum.index CartanDatum.doubledA1)
          ![1] CartanDatum.vecOne_default y := by
  rw [RestrictedUq.weightProj, dif_pos (WeylModule.isCompl_weightSpace_natural _ B _ ![1]
      CartanDatum.vecOne_default y)]
  exact WeylModule.projection_weightSpace_natural _ B _ ![1] CartanDatum.vecOne_default y _

/-- The parameter `q_i = q ^ d_i` of the doubled datum `A₁` at `q = s ^ 2` is `s ^ 4`. -/
theorem parameter_doubled :
    (s ^ CartanDatum.index CartanDatum.doubledA1) ^ CartanDatum.doubledA1.d 0 = s ^ (4 : ℤ) := by
  rw [CartanDatum.index_doubledA1, CartanDatum.d_doubledA1, ← zpow_natCast, ← zpow_mul]
  norm_num

/-- For the doubled datum `A₁`, where the form is twice that of `A₁`, the braiding of the natural
module with itself on `v₀ ⊗ v₀` is the scalar `s ^ 2`. -/
theorem braiding_doubled_hw_hw :
    RestrictedUq.braiding CartanDatum.doubledA1 s (doubled B s) (doubled B s) [0]
        (u₀ B s ⊗ₜ[B] u₀ B s) = (s : B) ^ 2 • (u₀ B s ⊗ₜ[B] u₀ B s) := by
  have hP := funext (weightProj_doubled B s)
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_hw_hw, CartanDatum.scaledWeightForm_doubledA1]
  simp

/-- For the doubled datum `A₁`, where `q_i = q ^ 2 = s ^ 4`, the braiding of the natural module
with itself on `v₁ ⊗ v₀` is `s⁻² v₀ ⊗ v₁ + (s² - s⁻⁶) v₁ ⊗ v₀`: the coefficient
`s⁻² (q_i - q_i⁻¹)` involves the symmetrizer. -/
theorem braiding_doubled_low_hw :
    RestrictedUq.braiding CartanDatum.doubledA1 s (doubled B s) (doubled B s) [0]
        (u₁ B s ⊗ₜ[B] u₀ B s) = ((s⁻¹ : Bˣ) : B) ^ 2 • (u₀ B s ⊗ₜ[B] u₁ B s) +
        ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 6) • (u₁ B s ⊗ₜ[B] u₀ B s) := by
  have hP := funext (weightProj_doubled B s)
  rw [RestrictedUq.braiding, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP, LinearMap.comp_apply,
    WeylModule.endTensorEnd_rMatrix_natural_low_hw, CartanDatum.scaledWeightForm_doubledA1,
    CartanDatum.scaledWeightForm_doubledA1, parameter_doubled]
  simp
  congr 1
  have h := s.inv_mul
  linear_combination ((s : B) ^ 2 * (((s⁻¹ : Bˣ) : B) * (s : B) + 1)) * h

/-- For the doubled datum `A₁` the pivot `K_{2ρ}` multiplies the highest weight vector of the
natural module by `q_i = s ^ 4`. -/
theorem twoRho_doubled_highestWeightVector :
    (doubled B s) (RestrictedUq.K (RootDatum.rootLattice CartanDatum.doubledA1) B
        (s ^ CartanDatum.index CartanDatum.doubledA1) CartanDatum.doubledA1.twoRho) (u₀ B s) =
      (s : B) ^ 4 • u₀ B s := by
  rw [CartanDatum.twoRho_doubledA1,
    WeylModule.action_K_root_highestWeightVector _ B _ ![1] CartanDatum.vecOne_default]
  congr 1
  have h := congrArg (fun u : Bˣ => (u : B)) (parameter_doubled B s)
  simpa using h

/-- For the doubled datum `A₁` the pivot `K_{2ρ}` multiplies the vector `F v₀` of the natural
module by `q_i⁻¹ = s ^ (-4)`. -/
theorem twoRho_doubled_lowVector :
    (doubled B s) (RestrictedUq.K (RootDatum.rootLattice CartanDatum.doubledA1) B
        (s ^ CartanDatum.index CartanDatum.doubledA1) CartanDatum.doubledA1.twoRho) (u₁ B s) =
      ((s⁻¹ : Bˣ) : B) ^ 4 • u₁ B s := by
  rw [CartanDatum.twoRho_doubledA1,
    WeylModule.action_K_root_lowVector _ B _ ![1] CartanDatum.vecOne_default]
  congr 1
  have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_doubled B s)
  simpa using h

/-- For the doubled datum `A₁` the twist of the natural module is the scalar `s ^ 6`, the value
`q^(x, x + 2ρ)` at its highest weight for the doubled form. -/
theorem twist_doubled :
    RestrictedUq.twist CartanDatum.doubledA1 s (doubled B s) [0] =
      (s : B) ^ 6 • (1 : Module.End B _) := by
  have hP := funext (weightProj_doubled B s)
  have hv : (((s ^ CartanDatum.index CartanDatum.doubledA1) ^ CartanDatum.doubledA1.d 0 :
      Bˣ) : B) = (s : B) ^ 4 := by
    have h := congrArg (fun u : Bˣ => (u : B)) (parameter_doubled B s)
    simpa using h
  have hv' : ((((s ^ CartanDatum.index CartanDatum.doubledA1) ^ CartanDatum.doubledA1.d 0)⁻¹ :
      Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 4 := by
    have h := congrArg (fun u : Bˣ => ((u⁻¹ : Bˣ) : B)) (parameter_doubled B s)
    simpa using h
  ext w
  rw [WeylModule.eq_smul_add_smul _ B _ ![1] CartanDatum.vecOne_default w, map_add, map_smul,
    map_smul, RestrictedUq.twist, RestrictedUq.rMatrix_singleton_eq_rMatrixAlong,
    RestrictedUq.rMatrixAlong_eq_rMatrix, hP,
    WeylModule.mul'_comm_rMatrix_natural_hw _ B _ ![1] CartanDatum.vecOne_default _ _ 0 _ _
      (twoRho_doubled_highestWeightVector B s),
    WeylModule.mul'_comm_rMatrix_natural_low _ B _ ![1] CartanDatum.vecOne_default _ _ 0 _ _ _
      (twoRho_doubled_highestWeightVector B s) (twoRho_doubled_lowVector B s),
    CartanDatum.scaledWeightForm_doubledA1, CartanDatum.scaledWeightForm_doubledA1,
    CartanDatum.scaledWeightForm_doubledA1, hv, hv']
  have e1 : ((s ^ (2 * (1 * 1) : ℤ) : Bˣ) : B) = (s : B) ^ 2 := by norm_num
  have e2 : ((s ^ (2 * (-1 * -1) : ℤ) : Bˣ) : B) = (s : B) ^ 2 := by norm_num
  have e3 : ((s ^ (2 * (1 * -1) : ℤ) : Bˣ) : B) = ((s⁻¹ : Bˣ) : B) ^ 2 := by norm_num
  have h1 : (s : B) ^ 2 * (s : B) ^ 4 = (s : B) ^ 6 := by ring
  have h2 : (s : B) ^ 2 * ((s⁻¹ : Bˣ) : B) ^ 4 +
      ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 4 - ((s⁻¹ : Bˣ) : B) ^ 4) * (s : B) ^ 4 = (s : B) ^ 6 := by
    have h := s.inv_mul
    linear_combination ((((s⁻¹ : Bˣ) : B) * (s : B) + 1) *
      ((s : B) ^ 6 - (s : B) ^ 2 * ((s⁻¹ : Bˣ) : B) ^ 4)) * h
  rw [e1, e2, e3, h1, h2, LinearMap.smul_apply, Module.End.one_apply, smul_add,
    smul_comm _ ((s : B) ^ 6), smul_comm _ ((s : B) ^ 6)]

end Doubled

section HighestWeight

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {B : Type*} [CommRing B]
  (s : Bˣ)
variable {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V)
  (σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W)

/-- The hypotheses on a weight vector in the tests on highest weight vectors: the module `ρ` has
finitely many weights, conjugation by the braid elements along the initial segments of the word
`w` fixes the identity of the module, and `v` lies in the weight space of `x`, which is
complementary to the span of the other weight spaces. -/
def IsWeightVectorAlong (w : List I) (x : I → ℤ) (v : V) : Prop :=
  (Function.support (RestrictedUq.weightProj ρ)).Finite ∧
    (∀ r : Fin w.length, RestrictedUq.braidConjugate C s ρ (w.take r) 1 = 1) ∧
    v ∈ RestrictedUq.weightSpace ρ x ∧
    IsCompl (RestrictedUq.weightSpace ρ x)
      (⨆ z : {z : I → ℤ // z ≠ x}, RestrictedUq.weightSpace ρ z)

/-- The hypotheses on a highest weight vector in the tests: those of `IsWeightVectorAlong`, the
divided powers `E_i^(t)` vanish on the module `ρ` for large `t`, and `v` is killed by the divided
powers `E_r^(t)`, `t ≠ 0`, of the root vectors of the word `w`. -/
def IsHighestWeightVectorAlong (w : List I) (x : I → ℤ) (v : V) : Prop :=
  IsWeightVectorAlong C s ρ w x v ∧
    (∀ i, ∃ N, ∀ t, N ≤ t →
      ρ (RestrictedUq.E (RootDatum.rootLattice C) B (s ^ C.index) i t) = 0) ∧
    ∀ (r : Fin w.length) (t : ℕ), t ≠ 0 → RestrictedUq.braidConjugate C s ρ (w.take r)
      (ρ (RestrictedUq.E (RootDatum.rootLattice C) B (s ^ C.index) (w.get r) t)) v = 0

variable {ρ σ}

/-- The R-matrix on the tensor of a highest weight vector and a weight vector, in every rank.
Let `ρ` and `σ` be modules with finitely many weights, on which the divided powers `E_i^(t)`
vanish for large `t`, and let `w` be a reduced word of the longest element such that conjugation
by the braid elements along its initial segments fixes the identity of both modules.  If `v` has
weight `x` in `ρ` and is killed by the divided powers `E_r^(t)`, `t ≠ 0`, of the root vectors of
`w`, and `u` has weight `y` in `σ`, then the R-matrix multiplies `v ⊗ u` by
`q^(x, y) = s ^ (D (x, y))`: only the diagonal factor contributes. -/
theorem rMatrix_apply_tmul_of_highestWeight {w : List I} (hw : C.IsLongestWord w)
    {x y : I → ℤ} {v : V} {u : W} (hv : IsHighestWeightVectorAlong C s ρ w x v)
    (hu : IsWeightVectorAlong C s σ w y u) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B) (RestrictedUq.rMatrix C s ρ σ w)
      (v ⊗ₜ[B] u) = ((s ^ C.scaledWeightForm x y : Bˣ) : B) • (v ⊗ₜ[B] u) := by
  obtain ⟨⟨hfρ, h1ρ, hv, hcv⟩, hN, hE⟩ := hv
  obtain ⟨hfσ, h1σ, hu, hcu⟩ := hu
  rw [RestrictedUq.rMatrix_eq_rMatrixAlong s ρ σ hw]
  exact RestrictedUq.endTensorEnd_rMatrixAlong_apply_tmul C s hfρ hfσ hN w h1ρ h1σ hv hcv hu hcu
    hE

/-- The braiding of a highest weight vector with a weight vector, in every rank: under the
hypotheses of `rMatrix_apply_tmul_of_highestWeight` the braiding sends `v ⊗ u` to
`q^(x, y) u ⊗ v`, for `v` a highest weight vector of weight `x` and `u` of weight `y`. -/
theorem braiding_apply_tmul_of_highestWeight {w : List I} (hw : C.IsLongestWord w)
    {x y : I → ℤ} {v : V} {u : W} (hv : IsHighestWeightVectorAlong C s ρ w x v)
    (hu : IsWeightVectorAlong C s σ w y u) :
    RestrictedUq.braiding C s ρ σ w (v ⊗ₜ[B] u) =
      ((s ^ C.scaledWeightForm x y : Bˣ) : B) • (u ⊗ₜ[B] v) := by
  rw [RestrictedUq.braiding, LinearMap.comp_apply,
    rMatrix_apply_tmul_of_highestWeight C s hw hv hu, map_smul, LinearEquiv.coe_coe,
    TensorProduct.comm_tmul]

/-- The twist on a highest weight vector, in every rank.  Let `ρ` be a module with finitely many
weights, on which the divided powers `E_i^(t)` vanish for large `t`, and let `w` be a reduced
word of the longest element such that conjugation by the braid elements along its initial
segments fixes the identity.  If `v` has weight `x`, is killed by the divided powers `E_r^(t)`,
`t ≠ 0`, of the root vectors of `w`, and is multiplied by `γ` by `K_{2ρ}`, then the twist
multiplies `v` by `q^(x, x) γ`; since `γ = q^(x, 2ρ)` on a vector of weight `x`, this is
`q^(x, x + 2ρ)`. -/
theorem twist_apply_of_highestWeight {w : List I} (hw : C.IsLongestWord w)
    {x : I → ℤ} {v : V} (hv : IsHighestWeightVectorAlong C s ρ w x v) {γ : B}
    (hg : ρ (RestrictedUq.K (RootDatum.rootLattice C) B (s ^ C.index) C.twoRho) v = γ • v) :
    RestrictedUq.twist C s ρ w v = (((s ^ C.scaledWeightForm x x : Bˣ) : B) * γ) • v := by
  obtain ⟨⟨hfρ, h1, hv, hcv⟩, hN, hE⟩ := hv
  exact RestrictedUq.twist_apply_of_highestWeight C s hfρ hN hw h1 hv hcv hE hg

end HighestWeight

section WeylRankOne

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- The Weyl module `V(n)` of highest weight `n` of quantum `sl₂` at the parameter `q = s ^ 2`:
the action of the restricted quantum group of type `A₁`. -/
noncomputable abbrev weyl (n : ℕ) :=
  WeylModule.action (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1))
    ![(n : ℤ)]

/-- The highest weight vector of the Weyl module `V(n)` of quantum `sl₂`. -/
noncomputable abbrev weylHigh (n : ℕ) :=
  WeylModule.highestWeightVector (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![(n : ℤ)]

/-- The `j`-th coordinate vector `e_j = F^(j) v_n` of the Weyl module `V(n)` of quantum `sl₂`, of
weight `n - 2 j` (`weylCoord_eq_F_weylHigh`). -/
noncomputable abbrev weylCoord (n : ℕ) (j : Fin (n + 1)) :=
  (WeylModule.rankOneCoord (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![(n : ℤ)] n rfl).symm (Pi.single j 1)

/-- The weight projections of the Weyl module `V(n)` of highest weight `n` of quantum `sl₂` are
the coordinate projections: the `j`-th coordinate vector has weight `n - 2 j`. -/
theorem weightProj_weylModule (n : ℕ) (y : Fin 1 → ℤ) :
    RestrictedUq.weightProj (weyl B s n) y =
      WeylModule.rankOneProj (CartanDatum.typeA 1) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![(n : ℤ)] n rfl y :=
  WeylModule.weightProj_rankOne _ B _ _ n rfl y

/-- The hypotheses of the tests on highest weight vectors hold for the highest weight vector of
the Weyl module `V(n)` of quantum `sl₂`, of weight `n`, along the word `0`. -/
theorem isHighestWeightVectorAlong_weylHigh (n : ℕ) :
    IsHighestWeightVectorAlong (CartanDatum.typeA 1) s (weyl B s n) [0] ![(n : ℤ)]
      (weylHigh B s n) :=
  ⟨⟨WeylModule.finite_support_weightProj_rankOne (CartanDatum.typeA 1) B _ _ n rfl,
      fun r => match r with | ⟨0, _⟩ => rfl,
      WeylModule.highestWeightVector_mem_weightSpace (CartanDatum.typeA 1) B _ _,
      WeylModule.isCompl_weightSpace_rankOne (CartanDatum.typeA 1) B _ _ n rfl _⟩,
    fun i => ⟨n + 1, fun t ht =>
      WeylModule.action_E_of_lt (CartanDatum.typeA 1) B _ _ n rfl i (by omega)⟩,
    fun r t ht => match r with
      | ⟨0, _⟩ => WeylModule.E_smul_highestWeightVector (CartanDatum.typeA 1) B _ _ 0 ht⟩

/-- The hypotheses of the tests on weight vectors hold for the `j`-th coordinate vector of the
Weyl module `V(n)` of quantum `sl₂`, of weight `n - 2 j`, along the word `0`. -/
theorem isWeightVectorAlong_weylCoord (n : ℕ) (j : Fin (n + 1)) :
    IsWeightVectorAlong (CartanDatum.typeA 1) s (weyl B s n) [0]
      (fun _ => (n : ℤ) - 2 * ((j : ℕ) : ℤ)) (weylCoord B s n j) :=
  ⟨WeylModule.finite_support_weightProj_rankOne (CartanDatum.typeA 1) B _ _ n rfl,
    fun r => match r with | ⟨0, _⟩ => rfl,
    Tilting.rankOneCoord_symm_single_mem_weightSpace (CartanDatum.typeA 1) B _ _ n rfl j,
    WeylModule.isCompl_weightSpace_rankOne (CartanDatum.typeA 1) B _ _ n rfl _⟩

/-- The braiding of two different modules: for the Weyl modules `V(m)` and `V(n)` of quantum
`sl₂`, of highest weights `m` and `n`, the braiding `V(m) ⊗ V(n) → V(n) ⊗ V(m)` sends the tensor
of the highest weight vector `v_m` and the `j`-th coordinate vector `e_j` of `V(n)`, of weight
`n - 2 j`, to `q^(m (n - 2 j) / 2) e_j ⊗ v_m = s ^ (m (n - 2 j)) e_j ⊗ v_m`, for all `m`, `n`
and at every unit `s` of every commutative ring. -/
theorem braiding_weylModule_hw_tmul (m n : ℕ) (j : Fin (n + 1)) :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (weyl B s m) (weyl B s n) [0]
        (weylHigh B s m ⊗ₜ[B] weylCoord B s n j) =
      ((s ^ ((m : ℤ) * ((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) •
        (weylCoord B s n j ⊗ₜ[B] weylHigh B s m) := by
  have h := braiding_apply_tmul_of_highestWeight (CartanDatum.typeA 1) s
    (CartanDatum.isLongestWord_singleton _ 0)
    (isHighestWeightVectorAlong_weylHigh B s m) (isWeightVectorAlong_weylCoord B s n j)
  rw [CartanDatum.scaledWeightForm_typeA_one] at h
  exact h

/-- The twist on modules of every highest weight: on the highest weight vector of the Weyl module
`V(n)` of quantum `sl₂` the twist is the scalar `q^(n (n + 2) / 2) = s ^ (n (n + 2))`, the value
`q^(x, x + 2ρ)` at the highest weight `x = n`; for `n = 0, 1, 2` the scalars are `1`, `s ^ 3`,
`s ^ 8`. -/
theorem twist_weylModule_highestWeightVector (n : ℕ) :
    RestrictedUq.twist (CartanDatum.typeA 1) s (weyl B s n) [0] (weylHigh B s n) =
      (s : B) ^ (n * (n + 2)) • weylHigh B s n := by
  have hg : weyl B s n
      (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) (CartanDatum.typeA 1).twoRho)
      (weylHigh B s n) =
      ((((s ^ CartanDatum.index (CartanDatum.typeA 1)) ^ (CartanDatum.typeA 1).d 0) ^
        (![(n : ℤ)] : Fin 1 → ℤ) 0 : Bˣ) : B) • weylHigh B s n := by
    rw [CartanDatum.twoRho_typeA_one]
    exact WeylModule.K_root_smul_highestWeightVector (CartanDatum.typeA 1) B _ ![(n : ℤ)] 0
  have h := twist_apply_of_highestWeight (CartanDatum.typeA 1) s
    (CartanDatum.isLongestWord_singleton _ 0)
    (isHighestWeightVectorAlong_weylHigh B s n) hg
  rw [CartanDatum.scaledWeightForm_typeA_one] at h
  refine h.trans ?_
  congr 1
  rw [← Units.val_mul, ← Units.val_pow_eq_pow_val]
  congr 1
  have hd : (CartanDatum.typeA 1).d 0 = 1 := rfl
  have hn : (![(n : ℤ)] : Fin 1 → ℤ) 0 = n := rfl
  rw [CartanDatum.index_typeA_one, hd, hn, pow_one, ← zpow_mul, ← zpow_add,
    ← zpow_natCast s (n * (n + 2))]
  congr 1
  push_cast
  ring

/-- The coordinate vectors of the Weyl module `V(n)` of quantum `sl₂` are the divided powers of
`F` on the highest weight vector: `e_j = F^(j) v_n`. -/
theorem weylCoord_eq_F_weylHigh (n : ℕ) (j : Fin (n + 1)) :
    weylCoord B s n j =
      weyl B s n (RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 1)) B
        (s ^ CartanDatum.index (CartanDatum.typeA 1)) 0 j) (weylHigh B s n) := by
  have h0 : weylHigh B s n = weylCoord B s n 0 :=
    ((LinearEquiv.symm_apply_eq _).mpr
      (WeylModule.rankOneCoord_highestWeightVector (CartanDatum.typeA 1) B _ _ n rfl).symm).symm
  have hF := Tilting.action_F_rankOneCoord_symm_single (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![(n : ℤ)] n rfl 0 (j : ℕ) (j := 0) (j' := j)
    (by simp)
  rw [h0]
  erw [hF]
  rw [qBinomial_self, one_smul]

/-- **The second divided powers.**  On the Weyl module `V(2)` of quantum `sl₂`, where `E^(2)` and
`F^(2)` do not vanish, the R-matrix sends the tensor `e_2 ⊗ e_0` of the lowest and the highest
weight vector to `q⁻² e_2 ⊗ e_0 + (q - q⁻¹) e_1 ⊗ e_1 + q⁻¹ (q - q⁻¹)² (q + q⁻¹) e_0 ⊗ e_2`,
`q = s ^ 2`.  The three terms are those of `t = 0, 1, 2` in the formula; the last one is the
term `E^(2) ⊗ F^(2)`, whose coefficient `q³ (1 - q⁻²)² [2]!` the diagonal factor multiplies by
`q⁻²`. -/
theorem rMatrix_weyl_two_low_hw :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 1) s (weyl B s 2) (weyl B s 2) [0])
        (weylCoord B s 2 2 ⊗ₜ[B] weylCoord B s 2 0) =
      ((s⁻¹ : Bˣ) : B) ^ 4 • (weylCoord B s 2 2 ⊗ₜ[B] weylCoord B s 2 0) +
        ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) • (weylCoord B s 2 1 ⊗ₜ[B] weylCoord B s 2 1) +
        (((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) ^ 2 *
            ((s : B) ^ 2 + ((s⁻¹ : Bˣ) : B) ^ 2)) •
          (weylCoord B s 2 0 ⊗ₜ[B] weylCoord B s 2 2) := by
  rw [RestrictedUq.rMatrix_singleton_eq_rMatrixAlong]
  exact Tilting.endTensorEnd_rMatrixAlong_weylModule_two_low_hw B s

/-- The braiding of the Weyl module `V(2)` of quantum `sl₂` with itself sends `e_2 ⊗ e_0` to
`q⁻² e_0 ⊗ e_2 + (q - q⁻¹) e_1 ⊗ e_1 + q⁻¹ (q - q⁻¹)² (q + q⁻¹) e_2 ⊗ e_0`, `q = s ^ 2`, with the
term of the second divided powers. -/
theorem braiding_weyl_two_low_hw :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (weyl B s 2) (weyl B s 2) [0]
        (weylCoord B s 2 2 ⊗ₜ[B] weylCoord B s 2 0) =
      ((s⁻¹ : Bˣ) : B) ^ 4 • (weylCoord B s 2 0 ⊗ₜ[B] weylCoord B s 2 2) +
        ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) • (weylCoord B s 2 1 ⊗ₜ[B] weylCoord B s 2 1) +
        (((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) ^ 2 *
            ((s : B) ^ 2 + ((s⁻¹ : Bˣ) : B) ^ 2)) •
          (weylCoord B s 2 2 ⊗ₜ[B] weylCoord B s 2 0) := by
  rw [RestrictedUq.braiding, LinearMap.comp_apply, rMatrix_weyl_two_low_hw]
  simp only [map_add, map_smul, LinearEquiv.coe_coe, TensorProduct.comm_tmul]

/-- The twist of the Weyl module `V(n)` of quantum `sl₂` on all its coordinate vectors, for every
`n`: it multiplies `e_j`, of weight `n - 2 j`, by the sum over `t` of
`c_t s^((n - 2j + 2t)(n - 2j)) q^(n - 2j + 2t) [n - j + t choose t] [j choose t]`, where
`q = s ^ 2` and `c_t = q^(t(t+1)/2) (1 - q⁻²)^t [t]!` is the coefficient of `E^(t) ⊗ F^(t)` in
the R-matrix; the terms `t > j` vanish. -/
theorem twist_weyl_coord (n : ℕ) (j : Fin (n + 1)) :
    RestrictedUq.twist (CartanDatum.typeA 1) s (weyl B s n) [0] (weylCoord B s n j) =
      (∑ t ∈ Finset.range (n + 1),
        (((s ^ 2) ^ (t * (t + 1) / 2) : Bˣ) : B) * (1 - (((s ^ 2) ^ (-2 : ℤ) : Bˣ) : B)) ^ t *
          qFactorial (s ^ 2) t *
          ((s ^ (((n : ℤ) - 2 * ((j : ℕ) : ℤ) + 2 * (t : ℤ)) *
            ((n : ℤ) - 2 * ((j : ℕ) : ℤ))) : Bˣ) : B) *
          (((s ^ 2) ^ ((n : ℤ) - 2 * ((j : ℕ) : ℤ) + 2 * (t : ℤ)) : Bˣ) : B) *
          (qBinomial (s ^ 2) (n - (j : ℕ) + t) t * qBinomial (s ^ 2) (j : ℕ) t)) •
        weylCoord B s n j :=
  Tilting.twist_rankOneCoord_symm_single B s n j

/-- **The twist with the second divided powers.**  The twist of the Weyl module `V(2)` of quantum
`sl₂` is the scalar `s ^ 8 = q ^ 4` on the whole module, the value `q^(x, x + 2ρ)` at the highest
weight `x = 2`: on the lowest weight vector `e_2` the terms `t = 0, 1, 2` of the formula
contribute `1`, `q² - q⁻²` and `q (q - q⁻¹)² (q + q⁻¹)`, which add up to `q ^ 4`. -/
theorem twist_weyl_two :
    RestrictedUq.twist (CartanDatum.typeA 1) s (weyl B s 2) [0] =
      (s : B) ^ 8 • (1 : Module.End B _) :=
  Tilting.twist_weylModule_two B s

end WeylRankOne

section Sl2Modules

/-- The restricted quantum group of type `A₁`, quantum `sl₂`, over `k` at `q = s ^ 2`. -/
abbrev RestrictedSl₂ {k : Type*} [Field k] (s : kˣ) : Type _ :=
  RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 1)) k (s ^ (CartanDatum.typeA 1).index)

variable {k : Type*} [Field k] (s : kˣ)
  {U V W U' V' : Type*} [AddCommGroup U] [Module k U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup U'] [Module k U'] [AddCommGroup V'] [Module k V']
  [Module.Finite k U] [Module.Finite k V] [Module.Finite k W] [Module.Finite k U']
  [Module.Finite k V']
  {ρ : RestrictedSl₂ s →ₐ[k] Module.End k U} {σ : RestrictedSl₂ s →ₐ[k] Module.End k V}
  {τ : RestrictedSl₂ s →ₐ[k] Module.End k W} {ρ' : RestrictedSl₂ s →ₐ[k] Module.End k U'}
  {σ' : RestrictedSl₂ s →ₐ[k] Module.End k V'}

/-- The braiding of quantum `sl₂` is natural: for homomorphisms of modules `f : U → U'` and
`g : V → V'` of finite-dimensional modules of type 1, the braiding of `U'` and `V'` after
`f ⊗ g` is `g ⊗ f` after the braiding of `U` and `V`. -/
theorem braiding_typeA_one_naturality (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hρ' : RestrictedUq.IsTypeOne ρ')
    (hσ' : RestrictedUq.IsTypeOne σ') {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    RestrictedUq.braiding (CartanDatum.typeA 1) s ρ' σ' [0] ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ RestrictedUq.braiding (CartanDatum.typeA 1) s ρ σ [0] :=
  RestrictedUq.braiding_typeA_one_naturality s hρ hσ hρ' hσ' hf hg

/-- **The twist is a natural automorphism.**  On all finite-dimensional modules of type 1 of
quantum `sl₂` over a field, at every unit `s` (roots of unity included), the twist of `U` is a
bijective homomorphism of modules `U → U`, and it commutes with every homomorphism of modules
`f : U → V`. -/
theorem twist_typeA_one_isRepHom_bijective_natural (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) :
    Hopf.IsRepHom ρ ρ (RestrictedUq.twist (CartanDatum.typeA 1) s ρ [0]) ∧
      Function.Bijective (RestrictedUq.twist (CartanDatum.typeA 1) s ρ [0]) ∧
      ∀ f : U →ₗ[k] V, Hopf.IsRepHom ρ σ f →
        f ∘ₗ RestrictedUq.twist (CartanDatum.typeA 1) s ρ [0] =
          RestrictedUq.twist (CartanDatum.typeA 1) s σ [0] ∘ₗ f :=
  ⟨RestrictedUq.isRepHom_twist_typeA_one s hρ, RestrictedUq.bijective_twist_typeA_one s hρ,
    fun _ hf => RestrictedUq.twist_typeA_one_naturality s hρ hσ hf⟩

/-- The divided power `E^(t)` of the generator `E` of quantum `sl₂` at `q = s ^ 2`. -/
noncomputable abbrev E₁ (t : ℕ) : RestrictedSl₂ s :=
  RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 1)) k
    (s ^ (CartanDatum.typeA 1).index) 0 t

/-- On every finite-dimensional module of type 1 of quantum `sl₂`, at every unit `s`, the twist
multiplies a vector `v` of weight `x` that the divided powers `E^(t)`, `t ≠ 0`, kill by
`s ^ (x (x + 2)) = q^(x (x + 2) / 2)`, the value `q^(x, x + 2ρ)`; since the twist commutes with
the quantum group, it is this scalar on the submodule that `v` generates. -/
theorem twist_typeA_one_apply_of_highestWeight (hρ : RestrictedUq.IsTypeOne ρ)
    {x : Fin 1 → ℤ} {v : U} (hv : v ∈ RestrictedUq.weightSpace ρ x)
    (hE : ∀ t : ℕ, t ≠ 0 → ρ (E₁ s t) v = 0) :
    RestrictedUq.twist (CartanDatum.typeA 1) s ρ [0] v =
      ((s ^ (x 0 * (x 0 + 2)) : kˣ) : k) • v :=
  RestrictedUq.twist_typeA_one_apply_of_highestWeight s hρ hv hE

variable [Algebra ℚ k]

/-- **The braiding is an isomorphism of modules.**  On all finite-dimensional modules of type 1
of quantum `sl₂` over a field of characteristic zero, at every unit `s` (roots of unity
included), the braiding of `U` and `V` is a bijective homomorphism of modules from `U ⊗ V` to
`V ⊗ U`, the quantum group acting on tensor products through the coproduct. -/
theorem braiding_typeA_one_isRepHom_bijective (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ)
        (RestrictedUq.braiding (CartanDatum.typeA 1) s ρ σ [0]) ∧
      Function.Bijective (RestrictedUq.braiding (CartanDatum.typeA 1) s ρ σ [0]) :=
  ⟨RestrictedUq.isRepHom_braiding_typeA_one s hρ hσ,
    RestrictedUq.bijective_braiding_typeA_one s hρ hσ⟩

/-- The first hexagon identity for the braiding of quantum `sl₂`, on finite-dimensional modules
of type 1: the braiding of `U ⊗ V` and `W` is the braiding of `V` and `W` on the last two
factors followed by the braiding of `U` and `W` on the first two. -/
theorem braiding_typeA_one_tensorRep_left (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hτ : RestrictedUq.IsTypeOne τ) :
    RestrictedUq.braiding (CartanDatum.typeA 1) s (Hopf.tensorRep ρ σ) τ [0] =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (RestrictedUq.braiding (CartanDatum.typeA 1) s ρ τ [0]).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (RestrictedUq.braiding (CartanDatum.typeA 1) s σ τ [0]).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap :=
  RestrictedUq.braiding_typeA_one_tensorRep_left s hρ hσ hτ

/-- The second hexagon identity for the braiding of quantum `sl₂`, on finite-dimensional
modules of type 1: the braiding of `U` and `V ⊗ W` is the braiding of `U` and `V` on the first
two factors followed by the braiding of `U` and `W` on the last two. -/
theorem braiding_typeA_one_tensorRep_right (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hτ : RestrictedUq.IsTypeOne τ) :
    RestrictedUq.braiding (CartanDatum.typeA 1) s ρ (Hopf.tensorRep σ τ) [0] =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (RestrictedUq.braiding (CartanDatum.typeA 1) s ρ τ [0]).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (RestrictedUq.braiding (CartanDatum.typeA 1) s ρ σ [0]).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap :=
  RestrictedUq.braiding_typeA_one_tensorRep_right s hρ hσ hτ

/-- **The twist of the dual module (a ribbon axiom).**  For every finite-dimensional module `U`
of type 1 of quantum `sl₂` over a field of characteristic zero, at every unit `s` (roots of
unity included), the twist of the dual module of `U`, on which the quantum group acts by
`(a φ) v = φ (S(a) v)` with the antipode `S`, is the transpose of the twist of `U`:
`θ_(U*) = (θ_U)*`. -/
theorem twist_typeA_one_dualRep (hρ : RestrictedUq.IsTypeOne ρ) :
    RestrictedUq.twist (CartanDatum.typeA 1) s (Hopf.dualRep ρ) [0] =
      Module.Dual.transpose (R := k) (RestrictedUq.twist (CartanDatum.typeA 1) s ρ [0]) :=
  RestrictedUq.twist_typeA_one_dualRep s hρ

end Sl2Modules

section Sl2Balance

universe u

variable {k : Type u} [Field k] [Algebra ℚ k] (s : kˣ)
  {U V : Type u} [AddCommGroup U] [Module k U] [Module.Finite k U] [AddCommGroup V] [Module k V]
  [Module.Finite k V]
  {ρ : RestrictedSl₂ s →ₐ[k] Module.End k U} {σ : RestrictedSl₂ s →ₐ[k] Module.End k V}

/-- **The twist is balanced (the ribbon axiom).**  For all finite-dimensional modules `U` and
`V` of type 1 of quantum `sl₂` over a field of characteristic zero, at every unit `s` (roots of
unity included), the twist of the module `U ⊗ V`, on which the quantum group acts through the
coproduct, is the braiding of `U` and `V`, followed by the braiding of `V` and `U`, followed by
the tensor product of the twists: `θ_(U ⊗ V) = (θ_U ⊗ θ_V) c_(V, U) c_(U, V)`. -/
theorem twist_typeA_one_tensorRep (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) :
    RestrictedUq.twist (CartanDatum.typeA 1) s (Hopf.tensorRep ρ σ) [0] =
      TensorProduct.map (RestrictedUq.twist (CartanDatum.typeA 1) s ρ [0])
          (RestrictedUq.twist (CartanDatum.typeA 1) s σ [0]) ∘ₗ
        RestrictedUq.braiding (CartanDatum.typeA 1) s σ ρ [0] ∘ₗ
        RestrictedUq.braiding (CartanDatum.typeA 1) s ρ σ [0] :=
  RestrictedUq.twist_typeA_one_tensorRep s hρ hσ

end Sl2Balance

section VectorSl3

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- The vector module of quantum `sl₃` at the parameter `q = s ^ 3`: the action of the restricted
quantum group of type `A₂` on the column vectors of length three, the specialisation at `q` of the
vector representation of the generic quantum group, with `E_i e_{i+1} = e_i` and
`F_i e_i = e_{i+1}`. -/
noncomputable abbrev vector3 :=
  Sl3Vector.restrictedAction B (s ^ CartanDatum.index (CartanDatum.typeA 2))

/-- The basis vector `e_a` of the vector module of quantum `sl₃`, for `a = 0, 1, 2`. -/
abbrev e₃ (a : Fin 3) : Fin 3 → B :=
  Pi.single a 1

/-- The divided power `E_i^(n)` of the restricted quantum group of type `A₂` at `q = s ^ 3`. -/
noncomputable abbrev E₃ (i : Fin 2) (n : ℕ) :=
  RestrictedUq.E (RootDatum.rootLattice (CartanDatum.typeA 2)) B
    (s ^ CartanDatum.index (CartanDatum.typeA 2)) i n

/-- The divided power `F_i^(n)` of the restricted quantum group of type `A₂` at `q = s ^ 3`. -/
noncomputable abbrev F₃ (i : Fin 2) (n : ℕ) :=
  RestrictedUq.F (RootDatum.rootLattice (CartanDatum.typeA 2)) B
    (s ^ CartanDatum.index (CartanDatum.typeA 2)) i n

/-- The element `K_μ` of the restricted quantum group of type `A₂` at `q = s ^ 3`. -/
noncomputable abbrev K₃ (μ : Fin 2 →₀ ℤ) :=
  RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B
    (s ^ CartanDatum.index (CartanDatum.typeA 2)) μ

/-- The generators on the basis of the vector module of quantum `sl₃`: `E_i` sends `e_{i+1}` to
`e_i` and kills the other basis vectors, `F_i` sends `e_i` to `e_{i+1}` and kills the others, and
`K_μ` multiplies `e_0`, `e_1`, `e_2` by `q ^ μ₀`, `q ^ (μ₁ - μ₀)`, `q ^ (-μ₁)`: the weights are
`ϖ₁`, `ϖ₂ - ϖ₁`, `-ϖ₂`. -/
theorem vector3_generators (i : Fin 2) (μ : Fin 2 →₀ ℤ) (a : Fin 3) :
    vector3 B s (E₃ B s i 1) (e₃ B a) = (if a = i.succ then e₃ B i.castSucc else 0) ∧
    vector3 B s (F₃ B s i 1) (e₃ B a) = (if a = i.castSucc then e₃ B i.succ else 0) ∧
    vector3 B s (K₃ B s μ) (e₃ B a) =
      (((s ^ 3) ^ (![μ 0, μ 1 - μ 0, -μ 1] a) : Bˣ) : B) • e₃ B a := by
  refine ⟨Sl3Vector.restrictedAction_E_one_single B _ i a,
    Sl3Vector.restrictedAction_F_one_single B _ i a, ?_⟩
  rw [Sl3Vector.restrictedAction_K_single, QuantumInvariant.index_typeA_two]
  rfl

/-- The weight projections of the vector module of quantum `sl₃` are the coordinate projections,
at every unit `s`: the basis vectors `e_0`, `e_1`, `e_2` have the weights `(1, 0)`, `(-1, 1)`,
`(0, -1)`. -/
theorem weightProj_vector3 (y : Fin 2 → ℤ) (a : Fin 3) :
    RestrictedUq.weightProj (vector3 B s) y (e₃ B a) =
      if ![![1, 0], ![-1, 1], ![0, -1]] a = y then e₃ B a else 0 := by
  rw [Sl3Vector.weightProj_restrictedAction, Matrix.toLin'_apply,
    Sl3Vector.nat3W_eq_diagonal, Matrix.diagonal_mulVec_single, mul_one]
  show (Pi.single a (if Sl3Vector.weightCoord a = y then (1 : B) else 0) : Fin 3 → B) =
    if Sl3Vector.weightCoord a = y then Pi.single a 1 else 0
  split_ifs
  · rfl
  · exact Pi.single_zero a

/-- **Both reduced words of the longest element.**  In type `A₂` the reduced words of the longest
element of the Weyl group are exactly `0, 1, 0` and `1, 0, 1`, and on the vector module of quantum
`sl₃` the R-matrix along the one is equal to the R-matrix along the other: the root vectors
`T₀(E₁)`, `T₀(F₁)` of the first word and `T₁(E₀)`, `T₁(F₀)` of the second differ by the factors
`-q⁻¹` and `-q`, which cancel in the formula. -/
theorem rMatrix_vector3_word :
    (∀ w : List (Fin 2), (CartanDatum.typeA 2).IsLongestWord w ↔ w = [0, 1, 0] ∨ w = [1, 0, 1]) ∧
      RestrictedUq.rMatrix (CartanDatum.typeA 2) s (vector3 B s) (vector3 B s) [0, 1, 0] =
        RestrictedUq.rMatrix (CartanDatum.typeA 2) s (vector3 B s) (vector3 B s) [1, 0, 1] := by
  refine ⟨CartanDatum.isLongestWord_typeA_two_iff, ?_⟩
  rw [Sl3Vector.rMatrix_restrictedAction B s CartanDatum.isLongestWord_typeA_two,
    Sl3Vector.rMatrix_restrictedAction B s CartanDatum.isLongestWord_typeA_two',
    Sl3Vector.rMatrixAlong_restrictedAction B s CartanDatum.isLongestWord_typeA_two,
    Sl3Vector.rMatrixAlong_restrictedAction B s CartanDatum.isLongestWord_typeA_two']

/-- The R-matrix of the vector module of quantum `sl₃` with itself, at `q = s ^ 3`, along every
reduced word `w` of the longest element:
`e_a ⊗ e_b ↦ s⁻¹ (q^δ_ab e_a ⊗ e_b + [b < a] (q - q⁻¹) e_b ⊗ e_a)`, the standard R-matrix of the
vector representation with the factor `s⁻¹ = q^(-1/3)`; the three terms `e_b ⊗ e_a`, `b < a`,
come from the three positive roots. -/
theorem rMatrix_vector3 {w : List (Fin 2)} (hw : (CartanDatum.typeA 2).IsLongestWord w)
    (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 2) s (vector3 B s) (vector3 B s) w)
        (e₃ B a ⊗ₜ[B] e₃ B b) =
      ((s⁻¹ : Bˣ) : B) • ((if a = b then (s : B) ^ 3 else 1) • (e₃ B a ⊗ₜ[B] e₃ B b) +
        (if b < a then (s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3 else 0) • (e₃ B b ⊗ₜ[B] e₃ B a)) := by
  rw [Sl3Vector.rMatrix_restrictedAction B s hw]
  exact Sl3Vector.endTensorEnd_rMatrixAlong_restrictedAction_single B s hw a b

/-- The braiding of the vector module of quantum `sl₃` with itself, at `q = s ^ 3`, along every
reduced word `w` of the longest element:
`e_a ⊗ e_b ↦ s⁻¹ (q^δ_ab e_b ⊗ e_a + [b < a] (q - q⁻¹) e_a ⊗ e_b)`. -/
theorem braiding_vector3 {w : List (Fin 2)} (hw : (CartanDatum.typeA 2).IsLongestWord w)
    (a b : Fin 3) :
    RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (vector3 B s) w
        (e₃ B a ⊗ₜ[B] e₃ B b) =
      ((s⁻¹ : Bˣ) : B) • ((if a = b then (s : B) ^ 3 else 1) • (e₃ B b ⊗ₜ[B] e₃ B a) +
        (if b < a then (s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3 else 0) • (e₃ B a ⊗ₜ[B] e₃ B b)) :=
  Sl3Vector.braiding_restrictedAction_single B s hw a b

/-- The twist of the vector module of quantum `sl₃`, along every reduced word `w` of the longest
element, is the scalar `s ^ 8 = q^(8/3)`: the value `q^(x, x + 2ρ)` at the highest weight
`x = ϖ₁`, with `(ϖ₁, ϖ₁) = 2/3` and `(ϖ₁, 2ρ) = 2`.  Here `2ρ` is the sum of three positive
roots and is not a simple root. -/
theorem twist_vector3 {w : List (Fin 2)} (hw : (CartanDatum.typeA 2).IsLongestWord w) :
    RestrictedUq.twist (CartanDatum.typeA 2) s (vector3 B s) w =
      (s : B) ^ 8 • (1 : Module.End B (Fin 3 → B)) :=
  Sl3Vector.twist_restrictedAction B s hw

/-- The hypotheses of the tests on weight vectors hold in rank two: for every basis vector of
the vector module of quantum `sl₃`, along every reduced word of the longest element. -/
theorem isWeightVectorAlong_vector3 (w : List (Fin 2)) (a : Fin 3) :
    IsWeightVectorAlong (CartanDatum.typeA 2) s (vector3 B s) w
      (![![1, 0], ![-1, 1], ![0, -1]] a) (e₃ B a) :=
  ⟨Sl3Vector.finite_support_weightProj_restrictedAction B _,
    fun _ => Sl3Vector.braidConjugate_restrictedAction_one B s _,
    Sl3Vector.single_mem_weightSpace B _ a, Sl3Vector.isCompl_weightSpace B _ _⟩

/-- The hypotheses of the tests on highest weight vectors hold in rank two: the basis vector
`e_0` of the vector module of quantum `sl₃`, of weight `ϖ₁ = (1, 0)`, is killed by the root
vectors of both reduced words of the longest element. -/
theorem isHighestWeightVectorAlong_vector3 {w : List (Fin 2)}
    (hw : (CartanDatum.typeA 2).IsLongestWord w) :
    IsHighestWeightVectorAlong (CartanDatum.typeA 2) s (vector3 B s) w ![1, 0] (e₃ B 0) :=
  ⟨isWeightVectorAlong_vector3 B s w 0,
    fun i => ⟨2, fun _ ht => Sl3Vector.restrictedAction_E_of_two_le B _ i ht⟩,
    fun r _ ht => Sl3Vector.braidConjugate_restrictedAction_E_single_zero B s hw r ht⟩

/-- The test on highest weight vectors in rank two: by `braiding_apply_tmul_of_highestWeight`
the braiding of the vector module of quantum `sl₃` sends `e_0 ⊗ e_a` to `q^(ϖ₁, ε_a) e_a ⊗ e_0`,
that is to `s² e_0 ⊗ e_0` for `a = 0` and to `s⁻¹ e_a ⊗ e_0` otherwise, along every reduced word
of the longest element; this agrees with `braiding_vector3`. -/
theorem braiding_vector3_hw_tmul {w : List (Fin 2)} (hw : (CartanDatum.typeA 2).IsLongestWord w)
    (a : Fin 3) :
    RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (vector3 B s) w
        (e₃ B 0 ⊗ₜ[B] e₃ B a) =
      ((s ^ (if a = 0 then 2 else -1 : ℤ) : Bˣ) : B) • (e₃ B a ⊗ₜ[B] e₃ B 0) := by
  have h : RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (vector3 B s) w
      (e₃ B 0 ⊗ₜ[B] e₃ B a) =
      ((s ^ (CartanDatum.typeA 2).scaledWeightForm (Sl3Vector.weightCoord 0)
        (Sl3Vector.weightCoord a) : Bˣ) : B) • (e₃ B a ⊗ₜ[B] e₃ B 0) :=
    braiding_apply_tmul_of_highestWeight (CartanDatum.typeA 2) s hw
      (isHighestWeightVectorAlong_vector3 B s hw) (isWeightVectorAlong_vector3 B s w a)
  rw [h, Sl3Vector.scaledWeightForm_weightCoord]
  congr 3
  exact if_congr eq_comm rfl rfl

/-- The test on highest weight vectors in rank two: by `twist_apply_of_highestWeight` the twist
of the vector module of quantum `sl₃` multiplies `e_0` by `q^(ϖ₁, ϖ₁) q^(ϖ₁, 2ρ) = s² s⁶`, along
every reduced word of the longest element; this agrees with `twist_vector3`. -/
theorem twist_vector3_highestWeight {w : List (Fin 2)}
    (hw : (CartanDatum.typeA 2).IsLongestWord w) :
    RestrictedUq.twist (CartanDatum.typeA 2) s (vector3 B s) w (e₃ B 0) =
      (((s ^ (2 : ℤ) : Bˣ) : B) * (s : B) ^ 6) • e₃ B 0 := by
  have hg : vector3 B s (RestrictedUq.K (RootDatum.rootLattice (CartanDatum.typeA 2)) B
      (s ^ CartanDatum.index (CartanDatum.typeA 2)) (CartanDatum.typeA 2).twoRho) (e₃ B 0) =
      (s : B) ^ 6 • e₃ B 0 := by
    rw [Sl3Vector.restrictedAction_K_single, QuantumInvariant.twoRho_typeA_two,
      QuantumInvariant.index_typeA_two]
    congr 1
    simp [Sl3Vector.torusExp, ← pow_mul]
  have h : RestrictedUq.twist (CartanDatum.typeA 2) s (vector3 B s) w (e₃ B 0) =
      (((s ^ (CartanDatum.typeA 2).scaledWeightForm (Sl3Vector.weightCoord 0)
        (Sl3Vector.weightCoord 0) : Bˣ) : B) * (s : B) ^ 6) • e₃ B 0 :=
    twist_apply_of_highestWeight (CartanDatum.typeA 2) s hw
      (isHighestWeightVectorAlong_vector3 B s hw) hg
  rw [h, Sl3Vector.scaledWeightForm_weightCoord, if_pos rfl]

/-- The second fundamental module of quantum `sl₃` at the parameter `q = s ^ 3`, the dual of the
vector module: the action of the restricted quantum group of type `A₂` on the column vectors of
length three in which every generator acts as the generator of the other index acts on the vector
module.  Its basis vectors `e₃ a`, `a = 0, 1, 2`, have the weights `ϖ₂`, `ϖ₁ - ϖ₂`, `-ϖ₁`. -/
noncomputable abbrev covector3 :=
  Sl3Vector.restrictedDualAction B (s ^ CartanDatum.index (CartanDatum.typeA 2))

/-- The generators on the second fundamental module of quantum `sl₃`: the divided powers
`E_i^(n)`, `F_i^(n)` and the elements `K_μ` act as `E_j^(n)`, `F_j^(n)` and `K_μ'` act on the
vector module, where `j` is the other index and `μ'` is `μ` with its two coordinates
exchanged. -/
theorem covector3_generators (i : Fin 2) (n : ℕ) (μ : Fin 2 →₀ ℤ) :
    covector3 B s (E₃ B s i n) = vector3 B s (E₃ B s i.rev n) ∧
    covector3 B s (F₃ B s i n) = vector3 B s (F₃ B s i.rev n) ∧
    covector3 B s (K₃ B s μ) = vector3 B s (K₃ B s (Finsupp.mapDomain Fin.rev μ)) :=
  ⟨Sl3Vector.restrictedDualAction_E B _ i n, Sl3Vector.restrictedDualAction_F B _ i n,
    Sl3Vector.restrictedDualAction_K B _ μ⟩

/-- **Two different modules in rank two, where the order of the factors matters.**  The R-matrix
of the vector module of quantum `sl₃` and the second fundamental module, at `q = s ^ 3`, along
every reduced word `w` of the longest element: it multiplies `e_a ⊗ e_b` by `s⁻²` for
`a + b = 2` and by `s` otherwise, and adds `s⁻² (q - q⁻¹) e_0 ⊗ e_2` to the image of `e_1 ⊗ e_1`
and `s⁻² (q - q⁻¹) (e_1 ⊗ e_1 - q⁻¹ e_0 ⊗ e_2)` to the image of `e_2 ⊗ e_0`.  On this tensor
product the factors of the three positive roots do not commute: the coefficient `-q⁻¹` is that
of the product in the order of the word, and in the opposite order it would be `-q`. -/
theorem rMatrix_vector3_covector3 {w : List (Fin 2)}
    (hw : (CartanDatum.typeA 2).IsLongestWord w) (a b : Fin 3) :
    Module.endTensorEndAlgHom (R := B) (S := B) (A := B)
        (RestrictedUq.rMatrix (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w)
        (e₃ B a ⊗ₜ[B] e₃ B b) =
      ((s ^ (if a = b.rev then -2 else 1 : ℤ) : Bˣ) : B) • (e₃ B a ⊗ₜ[B] e₃ B b) +
        (if a = 1 ∧ b = 1 then
            ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) else 0) •
          (e₃ B 0 ⊗ₜ[B] e₃ B 2) +
        (if a = 2 ∧ b = 0 then
            ((s⁻¹ : Bˣ) : B) ^ 2 * ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) else 0) •
          (e₃ B 1 ⊗ₜ[B] e₃ B 1 - ((s⁻¹ : Bˣ) : B) ^ 3 • (e₃ B 0 ⊗ₜ[B] e₃ B 2)) := by
  rw [Sl3Vector.rMatrix_restrictedAction_dual B s hw]
  exact Sl3Vector.endTensorEnd_rMatrixAlong_restrictedAction_dual_single B s hw a b

/-- On the vector module of quantum `sl₃` and the second fundamental module the R-matrix along
the reduced word `0, 1, 0` is equal to the R-matrix along `1, 0, 1`, although here the factors
of the formula do not commute. -/
theorem rMatrix_vector3_covector3_word :
    RestrictedUq.rMatrix (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) [0, 1, 0] =
      RestrictedUq.rMatrix (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) [1, 0, 1] := by
  rw [Sl3Vector.rMatrix_restrictedAction_dual B s CartanDatum.isLongestWord_typeA_two,
    Sl3Vector.rMatrix_restrictedAction_dual B s CartanDatum.isLongestWord_typeA_two',
    Sl3Vector.rMatrixAlong_restrictedAction_dual B s CartanDatum.isLongestWord_typeA_two,
    Sl3Vector.rMatrixAlong_restrictedAction_dual B s CartanDatum.isLongestWord_typeA_two']

/-- The braiding of two different modules in rank two: the braiding of the vector module of
quantum `sl₃` with the second fundamental module sends `e_2 ⊗ e_0` to
`s⁻² (e_0 ⊗ e_2 + (q - q⁻¹) (e_1 ⊗ e_1 - q⁻¹ e_2 ⊗ e_0))`, along every reduced word of the longest
element. -/
theorem braiding_vector3_covector3 {w : List (Fin 2)}
    (hw : (CartanDatum.typeA 2).IsLongestWord w) :
    RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w
        (e₃ B 2 ⊗ₜ[B] e₃ B 0) =
      ((s⁻¹ : Bˣ) : B) ^ 2 • (e₃ B 0 ⊗ₜ[B] e₃ B 2 +
        ((s : B) ^ 3 - ((s⁻¹ : Bˣ) : B) ^ 3) •
          (e₃ B 1 ⊗ₜ[B] e₃ B 1 - ((s⁻¹ : Bˣ) : B) ^ 3 • (e₃ B 2 ⊗ₜ[B] e₃ B 0))) := by
  rw [RestrictedUq.braiding, LinearMap.comp_apply, rMatrix_vector3_covector3 B s hw 2 0]
  simp
  module

/-- The action of `E_i` on the tensor product of two modules `ρ`, `σ` of the restricted quantum
group of type `A₂` at `q = s ^ 3` on the columns of length three, through the coproduct
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
noncomputable abbrev comulE₃
    (ρ σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B
      (s ^ CartanDatum.index (CartanDatum.typeA 2)) →ₐ[B] Module.End B (Fin 3 → B))
    (i : Fin 2) : Module.End B ((Fin 3 → B) ⊗[B] (Fin 3 → B)) :=
  TensorProduct.map (ρ (E₃ B s i 1))
      (σ (K₃ B s ((RootDatum.rootLattice (CartanDatum.typeA 2)).root i))) +
    TensorProduct.map LinearMap.id (σ (E₃ B s i 1))

/-- The action of `F_i` on the tensor product of two modules `ρ`, `σ` of the restricted quantum
group of type `A₂` at `q = s ^ 3` on the columns of length three, through the coproduct
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
noncomputable abbrev comulF₃
    (ρ σ : RestrictedUq (RootDatum.rootLattice (CartanDatum.typeA 2)) B
      (s ^ CartanDatum.index (CartanDatum.typeA 2)) →ₐ[B] Module.End B (Fin 3 → B))
    (i : Fin 2) : Module.End B ((Fin 3 → B) ⊗[B] (Fin 3 → B)) :=
  TensorProduct.map (ρ (F₃ B s i 1)) LinearMap.id +
    TensorProduct.map (ρ (K₃ B s (-(RootDatum.rootLattice (CartanDatum.typeA 2)).root i)))
      (σ (F₃ B s i 1))

/-- **The braiding of two different modules in rank two commutes with the generators.**  The
braiding of the vector module of quantum `sl₃` with the second fundamental module, along every
reduced word of the longest element, commutes with the generators `E_i` and `F_i`, `i = 0, 1`,
acting on the two tensor products through the coproduct `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem braiding_vector3_covector3_comp_comul {w : List (Fin 2)}
    (hw : (CartanDatum.typeA 2).IsLongestWord w) (i : Fin 2) :
    RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w ∘ₗ
          comulE₃ B s (vector3 B s) (covector3 B s) i =
        comulE₃ B s (covector3 B s) (vector3 B s) i ∘ₗ
          RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w ∧
      RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w ∘ₗ
          comulF₃ B s (vector3 B s) (covector3 B s) i =
        comulF₃ B s (covector3 B s) (vector3 B s) i ∘ₗ
          RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w :=
  ⟨Sl3Vector.braiding_restrictedAction_dual_comp_comul_E B s hw i,
    Sl3Vector.braiding_restrictedAction_dual_comp_comul_F B s hw i⟩

/-- The braiding of the vector module of quantum `sl₃` with the second fundamental module, along
every reduced word of the longest element, commutes with the elements `K_μ` acting on the two
tensor products through the coproduct `Δ K_μ = K_μ ⊗ K_μ`: with `E_i` and `F_i` of the previous
test, it commutes with all the generators of the quantum group. -/
theorem braiding_vector3_covector3_comp_comul_K {w : List (Fin 2)}
    (hw : (CartanDatum.typeA 2).IsLongestWord w) (μ : Fin 2 →₀ ℤ) :
    RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w ∘ₗ
        TensorProduct.map (vector3 B s (K₃ B s μ)) (covector3 B s (K₃ B s μ)) =
      TensorProduct.map (covector3 B s (K₃ B s μ)) (vector3 B s (K₃ B s μ)) ∘ₗ
        RestrictedUq.braiding (CartanDatum.typeA 2) s (vector3 B s) (covector3 B s) w :=
  Sl3Vector.braiding_restrictedAction_dual_comp_comul_K B s hw μ

end VectorSl3

section LatticeModules

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}
  {B₀ : Type*} [CommRing B₀] [IsDomain B₀] {s₀ : B₀ˣ}
  {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V₀ W₀ : Type*} [AddCommGroup V₀] [Module B₀ V₀] [AddCommGroup W₀] [Module B₀ W₀]
  {ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀}
  {σ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ W₀}

/-- **The reduced word does not matter on lattice modules.**  Let `B₀` be a domain in which
`2 ≠ 0` and `s₀` a unit such that `q = s₀ ^ D` is not a root of unity.  For two modules of
type 1 of the restricted quantum group at `q` on free `B₀`-modules with finite bases, in every
finite type, the R-matrix, the braiding and the twist along any two reduced words of the longest
element of the Weyl group are equal. -/
theorem rMatrix_braiding_twist_eq_of_isLongestWord_of_isDomain (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : RestrictedUq.IsTypeOne ρ₀)
    (hσ₀ : RestrictedUq.IsTypeOne σ₀) (b₀ : Module.Basis ι B₀ V₀) (c₀ : Module.Basis ι' B₀ W₀)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    RestrictedUq.rMatrix C s₀ ρ₀ σ₀ w = RestrictedUq.rMatrix C s₀ ρ₀ σ₀ w' ∧
      RestrictedUq.braiding C s₀ ρ₀ σ₀ w = RestrictedUq.braiding C s₀ ρ₀ σ₀ w' ∧
      RestrictedUq.twist C s₀ ρ₀ w = RestrictedUq.twist C s₀ ρ₀ w' := by
  have hR : RestrictedUq.rMatrix C s₀ ρ₀ σ₀ w = RestrictedUq.rMatrix C s₀ ρ₀ σ₀ w' := by
    rw [RestrictedUq.rMatrix_eq_rMatrixAlong s₀ ρ₀ σ₀ hw,
      RestrictedUq.rMatrix_eq_rMatrixAlong s₀ ρ₀ σ₀ hw',
      RestrictedUq.rMatrixAlong_eq_of_isLongestWord_of_isDomain h2 hq hρ₀ hσ₀ b₀ c₀ hw hw']
  have hT : RestrictedUq.rMatrix C s₀ ρ₀ ρ₀ w = RestrictedUq.rMatrix C s₀ ρ₀ ρ₀ w' := by
    rw [RestrictedUq.rMatrix_eq_rMatrixAlong s₀ ρ₀ ρ₀ hw,
      RestrictedUq.rMatrix_eq_rMatrixAlong s₀ ρ₀ ρ₀ hw',
      RestrictedUq.rMatrixAlong_eq_of_isLongestWord_of_isDomain h2 hq hρ₀ hρ₀ b₀ b₀ hw hw']
  refine ⟨hR, ?_, ?_⟩
  · rw [RestrictedUq.braiding, RestrictedUq.braiding, hR]
  · rw [RestrictedUq.twist, RestrictedUq.twist, hT]

/-- **The reduced word does not matter on base changes of lattice modules, at roots of unity
included.**  Let `ρ₀`, `σ₀` be lattice modules as above, with bases `b₀`, `c₀`, let
`φ : B₀ →+* B` be a homomorphism to a commutative ring and `s` the image of `s₀`.  Let `ρ`, `σ`
be modules of the restricted quantum group at `s ^ D` over `B`, with bases `b`, `c`, in which
the matrices of the divided powers `E_i^(n)`, `F_i^(n)` and of the `K_μ` are the images under
`φ` of their matrices on `ρ₀`, `σ₀`.  Then the R-matrix and the braiding of `ρ` and `σ` and the
twist of `ρ` along any two reduced words of the longest element are equal.  Nothing is asked of
`s ^ D`, which may be a root of unity of any order. -/
theorem rMatrix_braiding_twist_eq_of_isLongestWord_of_baseChange (h2 : (2 : B₀) ≠ 0)
    (hq : ∀ n : ℕ, n ≠ 0 → (s₀ ^ C.index) ^ n ≠ 1) (hρ₀ : RestrictedUq.IsTypeOne ρ₀)
    (hσ₀ : RestrictedUq.IsTypeOne σ₀) (b₀ : Module.Basis ι B₀ V₀) (c₀ : Module.Basis ι' B₀ W₀)
    {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ} (hs : Units.map (φ : B₀ →* B) s₀ = s)
    {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
    {ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B V}
    {σ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B W}
    (b : Module.Basis ι B V) (c : Module.Basis ι' B W)
    (hρE : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (RestrictedUq.E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (RestrictedUq.E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρF : ∀ i n, LinearMap.toMatrixAlgEquiv b (ρ (RestrictedUq.F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (RestrictedUq.F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hρK : ∀ μ, LinearMap.toMatrixAlgEquiv b (ρ (RestrictedUq.K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (RestrictedUq.K _ B₀ (s₀ ^ C.index) μ))).map φ)
    (hσE : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (RestrictedUq.E _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (RestrictedUq.E _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσF : ∀ i n, LinearMap.toMatrixAlgEquiv c (σ (RestrictedUq.F _ B (s ^ C.index) i n)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (RestrictedUq.F _ B₀ (s₀ ^ C.index) i n))).map φ)
    (hσK : ∀ μ, LinearMap.toMatrixAlgEquiv c (σ (RestrictedUq.K _ B (s ^ C.index) μ)) =
      (LinearMap.toMatrixAlgEquiv c₀ (σ₀ (RestrictedUq.K _ B₀ (s₀ ^ C.index) μ))).map φ)
    {w w' : List I} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    RestrictedUq.rMatrix C s ρ σ w = RestrictedUq.rMatrix C s ρ σ w' ∧
      RestrictedUq.braiding C s ρ σ w = RestrictedUq.braiding C s ρ σ w' ∧
      RestrictedUq.twist C s ρ w = RestrictedUq.twist C s ρ w' :=
  ⟨RestrictedUq.rMatrix_eq_of_isLongestWord_of_generators h2 hq hρ₀ hσ₀ b₀ c₀ φ hs b c
      hρE hρF hρK hσE hσF hσK hw hw',
    RestrictedUq.braiding_eq_of_isLongestWord_of_generators h2 hq hρ₀ hσ₀ b₀ c₀ φ hs b c
      hρE hρF hρK hσE hσF hσK hw hw',
    RestrictedUq.twist_eq_of_isLongestWord_of_generators h2 hq hρ₀ b₀ φ hs b
      hρE hρF hρK hw hw'⟩

omit [IsDomain B₀] in
/-- **Base changes exist.**  A module `ρ₀` of the restricted quantum group over `B₀` with a
finite basis `b₀` has a base change along every ring homomorphism `φ : B₀ →+* B`: a module over
`B` of the restricted quantum group at the image of the parameter, on the coordinate vectors,
in which the matrices of the divided powers `E_i^(n)`, `F_i^(n)` and of the `K_μ` are the images
under `φ` of their matrices on `ρ₀`. -/
theorem exists_baseChange
    (ρ₀ : RestrictedUq (RootDatum.rootLattice C) B₀ (s₀ ^ C.index) →ₐ[B₀] Module.End B₀ V₀)
    (b₀ : Module.Basis ι B₀ V₀) {B : Type*} [CommRing B] (φ : B₀ →+* B) {s : Bˣ}
    (hs : Units.map (φ : B₀ →* B) s₀ = s) :
    ∃ ρ : RestrictedUq (RootDatum.rootLattice C) B (s ^ C.index) →ₐ[B] Module.End B (ι → B),
      (∀ i n, LinearMap.toMatrixAlgEquiv (Pi.basisFun B ι)
          (ρ (RestrictedUq.E _ B (s ^ C.index) i n)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (RestrictedUq.E _ B₀ (s₀ ^ C.index) i n))).map φ) ∧
      (∀ i n, LinearMap.toMatrixAlgEquiv (Pi.basisFun B ι)
          (ρ (RestrictedUq.F _ B (s ^ C.index) i n)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (RestrictedUq.F _ B₀ (s₀ ^ C.index) i n))).map φ) ∧
      ∀ μ, LinearMap.toMatrixAlgEquiv (Pi.basisFun B ι)
          (ρ (RestrictedUq.K _ B (s ^ C.index) μ)) =
        (LinearMap.toMatrixAlgEquiv b₀ (ρ₀ (RestrictedUq.K _ B₀ (s₀ ^ C.index) μ))).map φ := by
  have hζ : Units.map (φ : B₀ →* B) (s₀ ^ C.index) = s ^ C.index := by rw [map_zpow, hs]
  refine ⟨RestrictedUq.baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀,
    fun i n => ?_, fun i n => ?_, fun μ => ?_⟩
  · exact RestrictedUq.toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀
      ⟨_, Algebra.subset_adjoin (Or.inl (Or.inl ⟨i, n, rfl⟩))⟩
  · exact RestrictedUq.toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀
      ⟨_, Algebra.subset_adjoin (Or.inl (Or.inr ⟨i, n, rfl⟩))⟩
  · exact RestrictedUq.toMatrixAlgEquiv_baseChangeRep (RootDatum.rootLattice C) φ hζ ρ₀ b₀
      ⟨_, Algebra.subset_adjoin (Or.inr ⟨μ, rfl⟩)⟩

end LatticeModules

section OrthogonalPair

variable (C : CartanDatum (Fin 2)) {k : Type*} [Field k] (s : kˣ)
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W)

/-- Type `A₁ × A₁`: for every Cartan datum on two indices with `a 0 1 = 0`, with any
symmetrizers, the longest element of the Weyl group has exactly the two reduced words `0 1` and
`1 0`. -/
theorem isLongestWord_orthogonal_pair (h : C.cartan 0 1 = 0) (w : List (Fin 2)) :
    C.IsLongestWord w ↔ w = [0, 1] ∨ w = [1, 0] :=
  C.isLongestWord_iff_of_cartan_eq_zero h w

/-- Type `A₁ × A₁`, all modules: for a Cartan datum on two indices with `a 0 1 = 0`, at every
unit `s` of a field and for every pair of modules, of any dimension, on which conjugation by the
braid element of each index fixes the identity, the R-matrix and the braiding are the same along
all reduced words of the longest element; the root vectors that the second letter of a word
gets from the braid element of the first are the generators of that letter. -/
theorem rMatrix_braiding_orthogonal_pair (h : C.cartan 0 1 = 0)
    (hρ : ∀ i, RestrictedUq.braidConjugate C s ρ [i] 1 = 1)
    (hσ : ∀ i, RestrictedUq.braidConjugate C s σ [i] 1 = 1)
    {w w' : List (Fin 2)} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    RestrictedUq.rMatrix C s ρ σ w = RestrictedUq.rMatrix C s ρ σ w' ∧
      RestrictedUq.braiding C s ρ σ w = RestrictedUq.braiding C s ρ σ w' ∧
      ∀ t : ℕ,
        RestrictedUq.braidConjugate C s ρ [0]
            (ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) 1 t)) =
          ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) 1 t) ∧
        RestrictedUq.braidConjugate C s σ [0]
            (σ (RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) 1 t)) =
          σ (RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) 1 t) := by
  have hR := RestrictedUq.rMatrix_eq_of_isLongestWord_of_cartan_eq_zero C h s ρ σ hρ hσ hw hw'
  refine ⟨hR, ?_, fun t => ⟨?_, ?_⟩⟩
  · rw [RestrictedUq.braiding, RestrictedUq.braiding, hR]
  · rw [RestrictedUq.braidConjugate_singleton_E C s ρ (by decide) h, hρ 0, mul_one]
  · rw [RestrictedUq.braidConjugate_singleton_F C s σ (by decide) h, hσ 0, mul_one]

/-- Type `A₁ × A₁`: the twist of a module on which conjugation by the braid element of each index
fixes the identity is the same along all reduced words of the longest element. -/
theorem twist_orthogonal_pair (h : C.cartan 0 1 = 0)
    (hρ : ∀ i, RestrictedUq.braidConjugate C s ρ [i] 1 = 1)
    {w w' : List (Fin 2)} (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    RestrictedUq.twist C s ρ w = RestrictedUq.twist C s ρ w' := by
  rw [RestrictedUq.twist, RestrictedUq.twist,
    RestrictedUq.rMatrix_eq_of_isLongestWord_of_cartan_eq_zero C h s ρ ρ hρ hρ hw hw']

end OrthogonalPair

section UqBraiding

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {s : kˣ} {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
  {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V)
  (σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W)
  (b : Module.Basis ι k V) (c : Module.Basis ι' k W)

/-- Over a field, when `q_i ≠ q_i⁻¹` for all `i`, a module of the restricted quantum group with a
finite basis is a matrix module of the quantum group `Uq` at the same parameter
(`RestrictedUq.uqMatrix`), in which `E_i`, `F_i` and `K_μ` act as `E_i^(1)`, `F_i^(1)` and
`K_μ`. -/
theorem uqMatrix_generators
    (hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (i : I) (μ : I →₀ ℤ) :
    RestrictedUq.uqMatrix hζ ρ b (Uq.E k (s ^ C.index) (RootDatum.rootLattice C) i) =
        LinearMap.toMatrixAlgEquiv b
          (ρ (RestrictedUq.E (RootDatum.rootLattice C) k (s ^ C.index) i 1)) ∧
      RestrictedUq.uqMatrix hζ ρ b (Uq.F k (s ^ C.index) (RootDatum.rootLattice C) i) =
        LinearMap.toMatrixAlgEquiv b
          (ρ (RestrictedUq.F (RootDatum.rootLattice C) k (s ^ C.index) i 1)) ∧
      RestrictedUq.uqMatrix hζ ρ b (Uq.K k (s ^ C.index) (RootDatum.rootLattice C) μ) =
        LinearMap.toMatrixAlgEquiv b
          (ρ (RestrictedUq.K (RootDatum.rootLattice C) k (s ^ C.index) μ)) :=
  ⟨(RestrictedUq.uqMatrix_E_F hζ i).1, (RestrictedUq.uqMatrix_E_F hζ i).2,
    RestrictedUq.uqMatrix_K μ⟩

/-- **The braiding of the modules of the quantum group.**  Over a field, at a parameter
`q = s ^ D` that is not a root of unity, let `ρ` and `σ` be modules of type 1 of the restricted
quantum group with finite bases `b` and `c`.  Along every word `w`, the braiding
`QuantumGroup.braiding` of the matrix modules of `σ` and `ρ` over the quantum group `Uq`, with
the exchange of the two factors undone, is the matrix of the R-matrix of `ρ` and `σ`. -/
theorem braiding_uqMatrix (hq : ∀ n : ℕ, n ≠ 0 → (s ^ C.index) ^ n ≠ 1)
    (hζ : ∀ i, (((s ^ C.index) ^ C.d i : kˣ) : k) - ((((s ^ C.index) ^ C.d i)⁻¹ : kˣ) : k) ≠ 0)
    (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) (w : List I) :
    (QuantumGroup.braiding C s (RestrictedUq.uqMatrix hζ σ c) (RestrictedUq.uqMatrix hζ ρ b)
        w).submatrix id Prod.swap =
      Matrix.kroneckerAlgEquiv ι ι' k
        (Algebra.TensorProduct.congr (LinearMap.toMatrixAlgEquiv b) (LinearMap.toMatrixAlgEquiv c)
          (RestrictedUq.rMatrix C s ρ σ w)) :=
  RestrictedUq.braiding_uqMatrix hq hζ hρ hσ w

end UqBraiding

section General

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  [Algebra ℚ k] (s : kˣ)
  {U V W U' V' : Type u} [AddCommGroup U] [Module k U] [Module.Finite k U] [AddCommGroup V]
  [Module k V] [Module.Finite k V] [AddCommGroup W] [Module k W] [Module.Finite k W]
  [AddCommGroup U'] [Module k U'] [Module.Finite k U'] [AddCommGroup V'] [Module k V']
  [Module.Finite k V']
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {τ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}
  {ρ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k U'}
  {σ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V'}

/-- **The braiding does not depend on the reduced word.**  Let `C` be a Cartan datum, `s` a unit
of a field of characteristic zero, a root of unity or not, and `U`, `V` finite-dimensional
modules of type 1 of the restricted quantum group at `q = s ^ D`: all of them, the simple
quotients at roots of unity and the modules that come from no lattice included.  Any two reduced
words of the longest element of the Weyl group give the same braiding `U ⊗ V → V ⊗ U`. -/
theorem braiding_eq_of_isLongestWord_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') :
    RestrictedUq.braiding C s ρ σ w = RestrictedUq.braiding C s ρ σ w' :=
  RestrictedUq.braiding_eq_of_isLongestWord C s hρ hσ hw hw'

/-- **The R-matrix does not depend on the reduced word.**  For all finite-dimensional modules
`U`, `V` of type 1, at every unit `s` of a field of characteristic zero, roots of unity
included, any two reduced words of the longest element of the Weyl group give the same element
of `End U ⊗ End V`.  An element of `End U ⊗ End V` is determined by its action on `U ⊗ V`, and
this action followed by the exchange of the factors is the braiding. -/
theorem rMatrix_eq_of_isLongestWord_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) {w w' : List I} (hw : C.IsLongestWord w)
    (hw' : C.IsLongestWord w') :
    RestrictedUq.rMatrix C s ρ σ w = RestrictedUq.rMatrix C s ρ σ w' := by
  have h := RestrictedUq.braiding_eq_of_isLongestWord C s hρ hσ hw hw'
  have hinj : Function.Injective
      (Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := U) (N := V)) := by
    have hfun : ∀ x : Module.End k U ⊗[k] Module.End k V,
        Module.endTensorEndAlgHom (R := k) (S := k) (A := k) (M := U) (N := V) x =
          homTensorHomEquiv k U V U V x := by
      intro x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul f g =>
        rw [Module.endTensorEndAlgHom_apply, homTensorHomEquiv_apply, homTensorHomMap_apply]
        rfl
      | add x y hx hy => rw [map_add, map_add, hx, hy]
    intro x y hxy
    rw [hfun, hfun] at hxy
    exact (homTensorHomEquiv k U V U V).injective hxy
  refine hinj (LinearMap.ext fun t => (TensorProduct.comm k U V).injective ?_)
  exact LinearMap.congr_fun h t

/-- **The twist does not depend on the reduced word.**  For every finite-dimensional module `U`
of type 1, at every unit `s` of a field of characteristic zero, roots of unity included, any two
reduced words of the longest element of the Weyl group give the same twist of `U`. -/
theorem twist_eq_of_isLongestWord_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ) {w w' : List I}
    (hw : C.IsLongestWord w) (hw' : C.IsLongestWord w') :
    RestrictedUq.twist C s ρ w = RestrictedUq.twist C s ρ w' := by
  rw [RestrictedUq.twist, RestrictedUq.twist,
    rMatrix_eq_of_isLongestWord_of_isTypeOne C s hρ hρ hw hw']

/-- **The braiding is an isomorphism of modules.**  For all finite-dimensional modules `U`, `V`
of type 1, at every unit `s` of a field of characteristic zero, roots of unity included, and
along every reduced word of the longest element, the braiding `U ⊗ V → V ⊗ U` commutes with the
action of the quantum group through the coproduct and is bijective. -/
theorem braiding_isRepHom_bijective_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) {w : List I} (hw : C.IsLongestWord w) :
    Hopf.IsRepHom (Hopf.tensorRep ρ σ) (Hopf.tensorRep σ ρ) (RestrictedUq.braiding C s ρ σ w) ∧
      Function.Bijective (RestrictedUq.braiding C s ρ σ w) :=
  ⟨RestrictedUq.isRepHom_braiding C s hρ hσ hw, RestrictedUq.bijective_braiding C s hρ hσ hw⟩

omit [Algebra ℚ k] in
/-- **The braiding is natural.**  For homomorphisms `f : U → U'` and `g : V → V'` of
finite-dimensional modules of type 1, all of them, at every unit `s` of a field and along every
list `w`, the braiding of `U'` and `V'` after `f ⊗ g` is `g ⊗ f` after the braiding of `U` and
`V`. -/
theorem braiding_naturality_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hρ' : RestrictedUq.IsTypeOne ρ')
    (hσ' : RestrictedUq.IsTypeOne σ') (w : List I) {f : U →ₗ[k] U'} {g : V →ₗ[k] V'}
    (hf : Hopf.IsRepHom ρ ρ' f) (hg : Hopf.IsRepHom σ σ' g) :
    RestrictedUq.braiding C s ρ' σ' w ∘ₗ TensorProduct.map f g =
      TensorProduct.map g f ∘ₗ RestrictedUq.braiding C s ρ σ w :=
  RestrictedUq.braiding_naturality C s hρ hσ hρ' hσ' w hf hg

/-- **The first hexagon identity**, for all finite-dimensional modules `U`, `V`, `W` of type 1,
at every unit `s` of a field of characteristic zero, roots of unity included, and along every
reduced word of the longest element: the braiding of `U ⊗ V` with `W` is the braiding of `V`
with `W` followed by the braiding of `U` with `W`. -/
theorem braiding_tensorRep_left_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hτ : RestrictedUq.IsTypeOne τ) {w : List I}
    (hw : C.IsLongestWord w) :
    RestrictedUq.braiding C s (Hopf.tensorRep ρ σ) τ w =
      (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (RestrictedUq.braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (RestrictedUq.braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap :=
  RestrictedUq.braiding_tensorRep_left C s hρ hσ hτ hw

/-- **The second hexagon identity**, for all finite-dimensional modules `U`, `V`, `W` of type
1, at every unit `s` of a field of characteristic zero, roots of unity included, and along every
reduced word of the longest element: the braiding of `U` with `V ⊗ W` is the braiding of `U`
with `V` followed by the braiding of `U` with `W`. -/
theorem braiding_tensorRep_right_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hτ : RestrictedUq.IsTypeOne τ) {w : List I}
    (hw : C.IsLongestWord w) :
    RestrictedUq.braiding C s ρ (Hopf.tensorRep σ τ) w =
      (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (RestrictedUq.braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (RestrictedUq.braiding C s ρ σ w).rTensor W ∘ₗ
        (TensorProduct.assoc k U V W).symm.toLinearMap :=
  RestrictedUq.braiding_tensorRep_right C s hρ hσ hτ hw

/-- **The Yang-Baxter equation**, for all finite-dimensional modules `U`, `V`, `W` of type 1,
at every unit `s` of a field of characteristic zero, roots of unity included, and along every
reduced word of the longest element: exchanging `U` with `V`, then `U` with `W`, then `V` with
`W` is the same as exchanging `V` with `W`, then `U` with `W`, then `U` with `V`. -/
theorem braiding_yangBaxter_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (hτ : RestrictedUq.IsTypeOne τ) {w : List I}
    (hw : C.IsLongestWord w) :
    (TensorProduct.assoc k W V U).toLinearMap ∘ₗ
        (RestrictedUq.braiding C s σ τ w).rTensor U ∘ₗ
        (TensorProduct.assoc k V W U).symm.toLinearMap ∘ₗ
        (RestrictedUq.braiding C s ρ τ w).lTensor V ∘ₗ
        (TensorProduct.assoc k V U W).toLinearMap ∘ₗ
        (RestrictedUq.braiding C s ρ σ w).rTensor W =
      (RestrictedUq.braiding C s ρ σ w).lTensor W ∘ₗ
        (TensorProduct.assoc k W U V).toLinearMap ∘ₗ
        (RestrictedUq.braiding C s ρ τ w).rTensor V ∘ₗ
        (TensorProduct.assoc k U W V).symm.toLinearMap ∘ₗ
        (RestrictedUq.braiding C s σ τ w).lTensor U ∘ₗ
        (TensorProduct.assoc k U V W).toLinearMap := by
  have hρσ : RestrictedUq.IsTypeOne (Hopf.tensorRep ρ σ) :=
    RestrictedUq.isTypeOne_tensorRep hρ hσ
  have hσρ : RestrictedUq.IsTypeOne (Hopf.tensorRep σ ρ) :=
    RestrictedUq.isTypeOne_tensorRep hσ hρ
  have h := RestrictedUq.braiding_naturality C s hρσ hτ hσρ hτ w
    (RestrictedUq.isRepHom_braiding C s hρ hσ hw) (Hopf.IsRepHom.id τ)
  rw [RestrictedUq.braiding_tensorRep_left C s hσ hρ hτ hw,
    RestrictedUq.braiding_tensorRep_left C s hρ hσ hτ hw] at h
  simpa only [LinearMap.comp_assoc, LinearMap.rTensor, LinearMap.lTensor] using h

omit [Algebra ℚ k] in
/-- **The twist is natural.**  The twist commutes with every homomorphism `f : U → V` of
finite-dimensional modules of type 1, all of them, at every unit `s` of a field and along every
list `w`. -/
theorem twist_naturality_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) (w : List I) {f : U →ₗ[k] V} (hf : Hopf.IsRepHom ρ σ f) :
    RestrictedUq.twist C s σ w ∘ₗ f = f ∘ₗ RestrictedUq.twist C s ρ w :=
  RestrictedUq.twist_naturality hρ hσ w hf

/-- **The twist of the dual module is the transpose of the twist**, for every
finite-dimensional module `U` of type 1, at every unit `s` of a field of characteristic zero,
roots of unity included, and along every reduced word of the longest element. -/
theorem twist_dualRep_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ) {w : List I}
    (hw : C.IsLongestWord w) :
    RestrictedUq.twist C s (Hopf.dualRep ρ) w =
      Module.Dual.transpose (R := k) (RestrictedUq.twist C s ρ w) :=
  RestrictedUq.twist_dualRep C s hρ hw

/-- **The twist is balanced (the ribbon axiom)**, for all finite-dimensional modules `U`, `V` of
type 1, at every unit `s` of a field of characteristic zero, roots of unity included, and along
every reduced word of the longest element: the twist of `U ⊗ V` is the braiding of `U` and `V`,
followed by the braiding of `V` and `U`, followed by the tensor product of the twists. -/
theorem twist_tensorRep_of_isTypeOne (hρ : RestrictedUq.IsTypeOne ρ)
    (hσ : RestrictedUq.IsTypeOne σ) {w : List I} (hw : C.IsLongestWord w) :
    RestrictedUq.twist C s (Hopf.tensorRep ρ σ) w =
      TensorProduct.map (RestrictedUq.twist C s ρ w) (RestrictedUq.twist C s σ w) ∘ₗ
        RestrictedUq.braiding C s σ ρ w ∘ₗ RestrictedUq.braiding C s ρ σ w := by
  have : Fact C.IsFiniteType := ⟨hw.isFiniteType⟩
  let _ := RestrictedUq.braidedCategoryOfIsLongestWord C s
    (RestrictedUq.typeOne C (s ^ C.index)) (fun _ h => h) hw
  exact RestrictedUq.twist_tensorRep_of_braidedCategory C s
    (RestrictedUq.typeOne C (s ^ C.index)) w (fun _ _ => rfl) ⟨⟨U, ρ⟩, hρ⟩ ⟨⟨V, σ⟩, hσ⟩

end General

end RestrictedBraiding

end QuantumGroup
