import Mathlib.Algebra.Category.ModuleCat.Algebra
import Canon.QuantumGroup.Deformation
import Canon.QuantumGroup.Verma.Sanity
import Canon.QuantumGroup.WeightModule.Sanity
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.Lie.Sl2Irrep
import Canon.Lemmas.QuantumGroup.Sl2Braiding
import Canon.Lemmas.QuantumGroup.HighestWeight.WeightsSimple
import Canon.Lemmas.QuantumGroup.HighestWeight.Classification
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Canon.Lemmas.QuantumGroup.TypeOne

/-!
# Tests for the quantum deformation of a module of a simple Lie algebra

Throughout, `q` is not a root of unity, as the definition requires.

* The primitive vectors of the defining module `ℂ²` of `sl₂`: a line of weight `1`, and none of
  any other weight.
* When all primitive vectors of `V` have one weight `x₀`, the deformation of `V` is a sum of
  copies of `L_q(x₀)`, as many as the dimension of their space.
* The deformation of the defining module of `sl₂` is the module `L_q(ϖ)` of quantum `sl₂`, also
  as an object of the category of modules; for `q` not a root of unity it has dimension two,
  the dimension of `ℂ²`.
* The adjoint module of `sl₂`: its primitive vectors are the multiples of `e`, of weight `2`; its
  deformation is `L_q(2ϖ)`, of dimension three.
* The deformation is the direct sum of the modules `L_q(x)` with its action of the quantum
  group, and the scalars of the ground field act on it as on the summands.
* The generators of the summands `L_q(x)` of a deformation: they are killed by the `E i`, have
  the weights `x`, with `K_i` acting by `q ^ (d i * x i)`, and generate the deformation. For
  some `i` the element `K_i` acts by `q ^ (x i)`: the quantum group is the one at `q`.
* The Cartan matrix of the datum is `a i j = α_j (h i)`, not its transpose: `f j` lowers the
  weight of a primitive vector of `V` by `α_j`, and `K_i` multiplies `F_j` of a generator of a
  copy of `L_q(x)` by `q_i ^ (x i - α_j (h i))`; with the transposed entry this fails when the
  matrix is not symmetric. On a generator `E_i F_i` acts by the quantum integer `[x i]` at `q_i`,
  as `e i f i` acts by `x i` on a primitive vector; `F_j` of a generator is not zero if `x j ≠ 0`.
* The deformation of a trivial module `V` is a trivial module of the quantum group, the sum of
  as many copies of `L_q(0)` as the dimension of `V`, and it has the dimension of `V`.
* Primitive vectors against Mathlib: a nonzero vector is primitive of weight `x` exactly when it
  is a primitive vector of eigenvalue `x i` of each `sl₂`-triple `h i`, `e i`, `f i`; its weight
  is dominant; isomorphic modules have isomorphic deformations.
* The deformation is a module of type 1.
* The multiplicities are given back: for a Cartan datum of finite type and `q` not a root of
  unity, the primitive vectors of weight `x` of the deformation of `V` (the vectors of weight `x`
  killed by all `E i`) form a space of the dimension of the space of primitive vectors of weight
  `x` of `V`, spanned by the generators of the copies of `L_q(x)`.
* Under the same hypotheses the deformation is a semisimple module of finite dimension; a module
  `V` has primitive vectors of finitely many weights only.
* The deformation is determined by the multiplicities: a semisimple module of finite dimension
  and type 1 with the multiplicities of `V` is isomorphic to the deformation of `V` (over an
  algebraically closed field in which `2 ≠ 0` semisimplicity is automatic), and two modules have
  isomorphic deformations exactly when they have the same multiplicities.
* A module of the same dimension that is not the deformation: the deformations of the defining
  module of `sl₂` and of its trivial module of dimension two are not isomorphic.
* A module that is not of type 1 is not a deformation: the module of dimension one of quantum
  `sl₂` on which `E` and `F` act as zero and `K` as `-1` is not the deformation of any module.
* The modules `V(n)` of `sl₂` of all dimensions `n + 1`: the primitive vectors of `V(n)` form a
  line, of weight `n`; its deformation is `L_q(nϖ)`, the module `V_n` of quantum `sl₂`, of
  dimension `n + 1` for `q` not a root of unity; `V(1)` is the defining module.
* Closed examples for quantum `sl₂` over `ℚ` at `q = 2`; the Cartan datum of `sl₂` with the
  symmetrizer `1` is admitted, the one with the symmetrizer `2` is not.
-/

namespace QuantumGroup

namespace DeformationSanity

open LieAlgebra Sl2Chevalley CategoryTheory ModuleCat

section HighestWeightSpace

/-- Primitive vectors of the defining module `ℂ²` of `sl₂`: the vector `(v₀, v₁)` is primitive of
weight `x` exactly when `v₁ = 0`, and `v₀ = 0` or `x = 1`. -/
theorem mem_primitiveVectorSpace_iff (x : Unit → ℤ) (v : Fin 2 → ℂ) :
    v ∈ (basis ℂ).primitiveVectorSpace (Fin 2 → ℂ) x ↔ v 1 = 0 ∧ (v 0 = 0 ∨ x () = 1) := by
  change ((∀ i : Unit, ⁅e ℂ, v⁆ = 0) ∧ ∀ i : Unit, ⁅h ℂ, v⁆ = (x i : ℂ) • v) ↔ _
  rw [e_lie_apply, h_lie_apply]
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : v 1 = 0 := by simpa using congrFun (h1 ()) 0
    refine ⟨h3, ?_⟩
    have h4 := congrFun (h2 ()) 0
    simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h4
    by_cases hv : v 0 = 0
    · exact Or.inl hv
    · refine Or.inr ?_
      have h5 : ((x () : ℂ) - 1) * v 0 = 0 := by rw [sub_mul, one_mul, ← h4, sub_self]
      have h6 : (x () : ℂ) = 1 := sub_eq_zero.1 ((mul_eq_zero.1 h5).resolve_right hv)
      exact_mod_cast h6
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · rw [h1]
      funext k
      fin_cases k <;> rfl
    · funext k
      fin_cases k
      · rcases h2 with h2 | h2
        · simp [h2]
        · simp [h2]
      · simp [h1]

/-- The defining module `ℂ²` of `sl₂` has no primitive vectors of a weight other than `1`. -/
theorem finrank_primitiveVectorSpace_of_ne {x : Unit → ℤ} (hx : x () ≠ 1) :
    Module.finrank ℂ ((basis ℂ).primitiveVectorSpace (Fin 2 → ℂ) x) = 0 := by
  have h : (basis ℂ).primitiveVectorSpace (Fin 2 → ℂ) x = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [mem_primitiveVectorSpace_iff] at hv
    rw [Submodule.mem_bot]
    funext k
    fin_cases k
    · exact hv.2.resolve_right hx
    · exact hv.1
  rw [h, finrank_bot]

/-- The primitive vectors of weight `1` of the defining module `ℂ²` of `sl₂` are the multiples
of the first basis vector: they form a line. -/
theorem finrank_primitiveVectorSpace_one :
    Module.finrank ℂ ((basis ℂ).primitiveVectorSpace (Fin 2 → ℂ) fun _ => 1) = 1 := by
  have h : (basis ℂ).primitiveVectorSpace (Fin 2 → ℂ) (fun _ => 1) =
      Submodule.span ℂ {(Pi.single 0 1 : Fin 2 → ℂ)} := by
    ext v
    rw [mem_primitiveVectorSpace_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨v 0, ?_⟩
      funext k
      fin_cases k
      · simp
      · simp [h1]
    · rintro ⟨a, rfl⟩
      exact ⟨by simp, Or.inr rfl⟩
  rw [h, finrank_span_singleton]
  intro h0
  have := congrFun h0 0
  simp at this

end HighestWeightSpace

section OneWeight

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- When the primitive vectors of `V` all have the weight `x₀`, the deformation of `V` is the sum
of as many copies of `L_q(x₀)` as the dimension of their space. -/
theorem nonempty_deformation_equiv (x₀ : ι → ℤ)
    (h : ∀ x, x ≠ x₀ → Module.finrank ℂ (b.primitiveVectorSpace V x) = 0) :
    Nonempty (deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      (Fin (Module.finrank ℂ (b.primitiveVectorSpace V x₀)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x₀))) := by
  classical
  have hsub : ∀ x, x ≠ x₀ → Subsingleton (Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
      SimpleModule q (RootDatum.rootLattice C) (C.weight x)) := by
    intro x hx
    have : IsEmpty (Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) := by
      rw [h x hx]
      infer_instance
    infer_instance
  refine ⟨LinearEquiv.ofLinearMap
    (DirectSum.component (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
      (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x₀)
    (DirectSum.lof (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
      (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x₀) ?_ ?_⟩
  · refine LinearMap.ext fun f => ?_
    exact DirectSum.component.lof_self (Uq k q (RootDatum.rootLattice C))
      (M := fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x₀ f
  · refine LinearMap.ext fun f => ?_
    refine DirectSum.ext_component (Uq k q (RootDatum.rootLattice C)) fun x => ?_
    by_cases hx : x = x₀
    · subst hx
      exact DirectSum.component.lof_self (Uq k q (RootDatum.rootLattice C))
        (M := fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
          SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x _
    · exact @Subsingleton.elim _ (hsub x hx) _ _

end OneWeight

section Sl2

open Sl2Braiding

variable {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The Cartan datum of `sl₂` has the Cartan matrix of the Chevalley generators of `sl₂`. -/
theorem cartan_datum (i j : Unit) : datum.cartan i j = (basis ℂ).A j i :=
  rfl

/-- The symmetrizer of the Cartan datum of `sl₂` is `1`. -/
theorem datum_d : ∃ i, datum.d i = 1 :=
  ⟨(), rfl⟩

/-- The deformation of the defining module `ℂ²` of `sl₂` is the module `L_q(ϖ)` of quantum
`sl₂`, the quotient of the Verma module of highest weight `ϖ`. -/
theorem nonempty_deformation_equiv_sl2 :
    Nonempty (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq
      ≃ₗ[Uq k q (RootDatum.rootLattice datum)]
        SimpleModule q (RootDatum.rootLattice datum) (datum.weight fun _ => 1)) := by
  obtain ⟨e1⟩ := nonempty_deformation_equiv (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq
    (fun _ => 1) (fun x hx => finrank_primitiveVectorSpace_of_ne fun h => hx (funext fun _ => h))
  exact ⟨e1.trans ((LinearEquiv.funCongrLeft _ _
    (finCongr finrank_primitiveVectorSpace_one.symm)).trans (LinearEquiv.funUnique (Fin 1) _ _))⟩

/-- In the category of modules of quantum `sl₂` the deformation of the defining module `ℂ²` of
`sl₂` is isomorphic to the object of the module `L_q(ϖ)`. -/
theorem nonempty_deformation_iso_sl2 :
    Nonempty (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq ≅
      ModuleCat.of (Uq k q (RootDatum.rootLattice datum))
        (SimpleModule q (RootDatum.rootLattice datum) (datum.weight fun _ => 1))) := by
  obtain ⟨f⟩ := nonempty_deformation_equiv_sl2 q hq
  exact ⟨f.toModuleIso⟩

/-- For `q` not a root of unity the deformation of the defining module `ℂ²` of `sl₂` has
dimension two. -/
theorem finrank_deformation_sl2 :
    Module.finrank k (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq) = 2 := by
  obtain ⟨e1⟩ := nonempty_deformation_equiv_sl2 q hq
  rw [(e1.restrictScalars k).finrank_eq]
  exact VermaSanity.finrank_simpleModule q (RootDatum.rootLattice datum)
    (datum.weight fun _ => 1) hq 1 weyl_hwt

end Sl2

section Adjoint

open Sl2Braiding

/-- Primitive vectors of the adjoint module of `sl₂`: the matrix `z` is primitive of weight `x`
exactly when it is a multiple of `e`, and is zero or `x = 2`. -/
theorem mem_primitiveVectorSpace_adjoint_iff (x : Unit → ℤ) (z : SpecialLinear.sl (Fin 2) ℂ) :
    z ∈ (basis ℂ).primitiveVectorSpace (SpecialLinear.sl (Fin 2) ℂ) x ↔
      z.val 1 0 = 0 ∧ z.val 0 0 = 0 ∧ (z.val 0 1 = 0 ∨ x () = 2) := by
  change ((∀ i : Unit, ⁅e ℂ, z⁆ = 0) ∧ ∀ i : Unit, ⁅h ℂ, z⁆ = (x i : ℂ) • z) ↔ _
  obtain ⟨e00, e01, e10⟩ := lie_e_val ℂ z
  obtain ⟨h00, h01, h10⟩ := lie_h_val ℂ z
  have key : (∀ i : Unit, ⁅h ℂ, z⁆ = (x i : ℂ) • z) ↔ ⁅h ℂ, z⁆ = (x () : ℂ) • z :=
    ⟨fun h => h (), fun h _ => h⟩
  have v00 : (((x () : ℂ) • z : SpecialLinear.sl (Fin 2) ℂ)).val 0 0 = (x () : ℂ) * z.val 0 0 :=
    rfl
  have v01 : (((x () : ℂ) • z : SpecialLinear.sl (Fin 2) ℂ)).val 0 1 = (x () : ℂ) * z.val 0 1 :=
    rfl
  have v10 : (((x () : ℂ) • z : SpecialLinear.sl (Fin 2) ℂ)).val 1 0 = (x () : ℂ) * z.val 1 0 :=
    rfl
  have z00 : ((0 : SpecialLinear.sl (Fin 2) ℂ)).val 0 0 = 0 := rfl
  have z01 : ((0 : SpecialLinear.sl (Fin 2) ℂ)).val 0 1 = 0 := rfl
  have z10 : ((0 : SpecialLinear.sl (Fin 2) ℂ)).val 1 0 = 0 := rfl
  rw [key, forall_const, ext_iff_val, ext_iff_val, e00, e01, e10, h00, h01, h10, v00, v01, v10,
    z00, z01, z10]
  constructor
  · rintro ⟨⟨h1, h2, -⟩, -, h3, -⟩
    have h1' : z.val 1 0 = 0 := by simpa using h1
    have h2' : z.val 0 0 = 0 := by simpa using h2
    refine ⟨h1', h2', ?_⟩
    by_cases hz : z.val 0 1 = 0
    · exact Or.inl hz
    · refine Or.inr ?_
      have h4 : ((x () : ℂ) - 2) * z.val 0 1 = 0 := by
        rw [sub_mul, ← h3, sub_self]
      have h6 : (x () : ℂ) = 2 := sub_eq_zero.1 ((mul_eq_zero.1 h4).resolve_right hz)
      exact_mod_cast h6
  · rintro ⟨h1, h2, h3⟩
    rw [h1, h2]
    refine ⟨⟨rfl, by simp, rfl⟩, by simp, ?_, by simp⟩
    rcases h3 with h3 | h3
    · rw [h3]
      simp
    · rw [h3]
      norm_num

/-- The adjoint module of `sl₂` has no primitive vectors of a weight other than `2`. -/
theorem finrank_primitiveVectorSpace_adjoint_of_ne {x : Unit → ℤ} (hx : x () ≠ 2) :
    Module.finrank ℂ ((basis ℂ).primitiveVectorSpace (SpecialLinear.sl (Fin 2) ℂ) x) = 0 := by
  have h : (basis ℂ).primitiveVectorSpace (SpecialLinear.sl (Fin 2) ℂ) x = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [mem_primitiveVectorSpace_adjoint_iff] at hz
    rw [Submodule.mem_bot, ext_iff_val]
    exact ⟨hz.2.1, hz.2.2.resolve_right hx, hz.1⟩
  rw [h, finrank_bot]

/-- The primitive vectors of weight `2` of the adjoint module of `sl₂` are the multiples of `e`:
they form a line. -/
theorem finrank_primitiveVectorSpace_adjoint_two :
    Module.finrank ℂ
      ((basis ℂ).primitiveVectorSpace (SpecialLinear.sl (Fin 2) ℂ) fun _ => 2) = 1 := by
  have he : (e ℂ).val 0 0 = 0 ∧ (e ℂ).val 0 1 = 1 ∧ (e ℂ).val 1 0 = 0 := by
    simp [Sl2Chevalley.e, SpecialLinear.val_single]
  have h : (basis ℂ).primitiveVectorSpace (SpecialLinear.sl (Fin 2) ℂ) (fun _ => 2) =
      Submodule.span ℂ {e ℂ} := by
    ext z
    rw [mem_primitiveVectorSpace_adjoint_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h1, h2, -⟩
      refine ⟨z.val 0 1, ?_⟩
      conv_rhs => rw [decomp ℂ z, h1, h2]
      simp
    · rintro ⟨a, rfl⟩
      have v00 : ((a • e ℂ : SpecialLinear.sl (Fin 2) ℂ)).val 0 0 = a * (e ℂ).val 0 0 := rfl
      have v10 : ((a • e ℂ : SpecialLinear.sl (Fin 2) ℂ)).val 1 0 = a * (e ℂ).val 1 0 := rfl
      rw [v00, v10, he.1, he.2.2, mul_zero]
      exact ⟨rfl, rfl, Or.inr rfl⟩
  rw [h, finrank_span_singleton]
  intro h0
  have h1 := congrArg (fun z : SpecialLinear.sl (Fin 2) ℂ => z.val 0 1) h0
  rw [he.2.1] at h1
  exact one_ne_zero h1

variable {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The deformation of the adjoint module of `sl₂` is the module `L_q(2ϖ)` of quantum `sl₂`. -/
theorem nonempty_deformation_equiv_adjoint :
    Nonempty (deformation (basis ℂ) (SpecialLinear.sl (Fin 2) ℂ) datum cartan_datum datum_d q hq
      ≃ₗ[Uq k q (RootDatum.rootLattice datum)]
        SimpleModule q (RootDatum.rootLattice datum) (datum.weight fun _ => 2)) := by
  obtain ⟨e1⟩ := nonempty_deformation_equiv (basis ℂ) (SpecialLinear.sl (Fin 2) ℂ) datum
    cartan_datum datum_d q hq (fun _ => 2)
    (fun x hx => finrank_primitiveVectorSpace_adjoint_of_ne fun h => hx (funext fun _ => h))
  exact ⟨e1.trans ((LinearEquiv.funCongrLeft _ _
    (finCongr finrank_primitiveVectorSpace_adjoint_two.symm)).trans
      (LinearEquiv.funUnique (Fin 1) _ _))⟩

/-- For `q` not a root of unity the deformation of the adjoint module of `sl₂` has dimension
three, the dimension of `sl₂`. -/
theorem finrank_deformation_adjoint :
    Module.finrank k
      (deformation (basis ℂ) (SpecialLinear.sl (Fin 2) ℂ) datum cartan_datum datum_d q hq) = 3 := by
  obtain ⟨e1⟩ := nonempty_deformation_equiv_adjoint q hq
  rw [(e1.restrictScalars k).finrank_eq]
  refine VermaSanity.finrank_simpleModule q (RootDatum.rootLattice datum)
    (datum.weight fun _ => 2) hq 2 ?_
  rw [weight_datum]
  simp [RootDatum.rootLattice, CartanDatum.rankOne]

end Adjoint

/-! ### The generators of the summands of the deformation -/

section Generators

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The deformation of `V` is the direct sum, over the weights `x`, of as many copies of the
module `L_q(x)` as the dimension of the space of primitive vectors of weight `x` of `V`. -/
noncomputable def toDirectSum : deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
    DirectSum (ι → ℤ) fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
      SimpleModule q (RootDatum.rootLattice C) (C.weight x) :=
  LinearEquiv.refl _ _

/-- The scalars of the ground field act on the deformation through the quantum group, and this
is their action on the copies of the modules `L_q(x)`. -/
theorem toDirectSum_smul (c : k) (m : deformation b V C hC hd q hq) :
    toDirectSum b V C hC hd q hq (c • m) = c • toDirectSum b V C hC hd q hq m :=
  map_smul ((toDirectSum b V C hC hd q hq).restrictScalars k) c m

attribute [local instance low] Classical.propDecidable in
/-- The generator of the `j`-th copy of `L_q(x)` in the deformation of `V`. -/
noncomputable def vac (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) :
    deformation b V C hC hd q hq :=
  (toDirectSum b V C hC hd q hq).symm (DirectSum.lof (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
    (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
      SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x
    (Pi.single j (simpleVac q (RootDatum.rootLattice C) (C.weight x))))

/-- Every `E i` kills the generators of the summands of the deformation. -/
theorem E_smul_vac (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) (i : ι) :
    Uq.E k q (RootDatum.rootLattice C) i • vac b V C hC hd q hq x j = 0 := by
  classical
  rw [vac, ← map_smul, ← map_smul, ← Pi.single_smul, E_smul_simpleVac, Pi.single_zero, map_zero,
    map_zero]

/-- The generator of a copy of `L_q(x)` in the deformation has the weight `x`: the element
`K μ` multiplies it by `q ^ (μ | x)`. -/
theorem K_smul_vac (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)))
    (μ : ι →₀ ℤ) :
    Uq.K k q (RootDatum.rootLattice C) μ • vac b V C hC hd q hq x j =
      ((q ^ C.weight x μ : kˣ) : k) • vac b V C hC hd q hq x j := by
  classical
  rw [← algebraMap_smul (Uq k q (RootDatum.rootLattice C)) ((q ^ C.weight x μ : kˣ) : k)
    (vac b V C hC hd q hq x j), vac, ← map_smul, ← map_smul, ← Pi.single_smul, K_smul_simpleVac,
    ← map_smul, ← map_smul, ← Pi.single_smul, algebraMap_smul]

/-- The symmetrizers enter through `q_i = q ^ d i`: the element `K_i` multiplies the generator
of a copy of `L_q(x)` by `q ^ (d i * x i) = q_i ^ (x i)`. -/
theorem K_root_smul_vac (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)))
    (i : ι) :
    Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) •
        vac b V C hC hd q hq x j =
      ((q ^ ((C.d i : ℤ) * x i) : kˣ) : k) • vac b V C hC hd q hq x j := by
  rw [K_smul_vac, LatticeDatum.weight_rootLattice_root]

/-- For some simple root `α_i` the element `K_i` multiplies the generator of every copy of
`L_q(x)` by `q ^ (x i)`: one of the symmetrizers of the datum is `1`, so the quantum group is
the one at `q` and not at a power of `q`. -/
theorem exists_K_root_smul_vac :
    ∃ i, ∀ (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))),
      Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) •
          vac b V C hC hd q hq x j =
        ((q ^ x i : kˣ) : k) • vac b V C hC hd q hq x j := by
  obtain ⟨i, hi⟩ : ∃ i, C.d i = 1 := hd
  exact ⟨i, fun x j => by rw [K_root_smul_vac, hi, Nat.cast_one, one_mul]⟩

/-- The generators of the summands generate the deformation as a module over the quantum
group. -/
theorem span_vac :
    Submodule.span (Uq k q (RootDatum.rootLattice C))
      (Set.range fun p : (x : ι → ℤ) × Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) =>
        vac b V C hC hd q hq p.1 p.2) = ⊤ := by
  classical
  rw [eq_top_iff]
  intro m _
  have hm : toDirectSum b V C hC hd q hq m ∈ (Submodule.span (Uq k q (RootDatum.rootLattice C))
      (Set.range fun p : (x : ι → ℤ) × Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) =>
        vac b V C hC hd q hq p.1 p.2)).map (toDirectSum b V C hC hd q hq).toLinearMap := by
    induction toDirectSum b V C hC hd q hq m using DirectSum.induction_on with
    | zero => exact Submodule.zero_mem _
    | add a a' ha ha' => exact Submodule.add_mem _ ha ha'
    | of x f =>
      rw [← Finset.univ_sum_single f, map_sum]
      refine Submodule.sum_mem _ fun j _ => ?_
      have hj : f j ∈ Submodule.span (Uq k q (RootDatum.rootLattice C))
          {simpleVac q (RootDatum.rootLattice C) (C.weight x)} := by
        rw [span_simpleVac]
        exact Submodule.mem_top
      obtain ⟨u, hu⟩ := Submodule.mem_span_singleton.mp hj
      refine ⟨u • vac b V C hC hd q hq x j,
        Submodule.smul_mem _ u (Submodule.subset_span ⟨⟨x, j⟩, rfl⟩), ?_⟩
      rw [LinearEquiv.coe_coe, map_smul, vac, LinearEquiv.apply_symm_apply, ← map_smul,
        ← Pi.single_smul, hu]
      rfl
  obtain ⟨m', hm', h⟩ := hm
  rwa [(toDirectSum b V C hC hd q hq).injective h] at hm'

end Generators

/-! ### Lowering the generators: the convention for the Cartan matrix -/

section Lowering

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V] in
/-- In the module `V` the generator `f j` lowers the weight by the simple root `α_j`: if `v` is a
primitive vector of weight `x`, then `h i` acts on `f j · v` by `x i - α_j (h i)`, where
`α_j (h i) = b.A j i`. -/
theorem lie_h_lie_f_of_mem_primitiveVectorSpace {x : ι → ℤ} {v : V}
    (hv : v ∈ b.primitiveVectorSpace V x) (i j : ι) :
    ⁅b.h i, ⁅b.f j, v⁆⁆ = ((x i - b.A j i : ℤ) : ℂ) • ⁅b.f j, v⁆ := by
  rw [leibniz_lie, b.lie_h_f j i, hv.2 i, lie_smul, neg_smul, neg_lie, zsmul_lie, Int.cast_sub,
    sub_smul, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul, neg_add_eq_sub]

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V] in
/-- In the module `V` a primitive vector `v` of weight `x` satisfies `e i · (f i · v) = x i • v`. -/
theorem lie_e_lie_f_of_mem_primitiveVectorSpace {x : ι → ℤ} {v : V}
    (hv : v ∈ b.primitiveVectorSpace V x) (i : ι) :
    ⁅b.e i, ⁅b.f i, v⁆⁆ = (x i : ℂ) • v := by
  rw [leibniz_lie, (b.sl2 i).lie_e_f, hv.2 i, hv.1 i, lie_zero, add_zero]

/-- The same holds in the deformation, and this is where the Cartan matrix of the datum `C` has
to be the matrix `a i j = α_j (h i) = b.A j i` of `𝔤` and not its transpose: `K_i` multiplies
`F_j` of a generator of a copy of `L_q(x)` by `q_i ^ (x i - b.A j i)`, with `q_i = q ^ d i`. -/
theorem K_root_smul_F_smul_vac (x : ι → ℤ)
    (j' : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) (i j : ι) :
    Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) •
        Uq.F k q (RootDatum.rootLattice C) j • vac b V C hC hd q hq x j' =
      ((q ^ ((C.d i : ℤ) * (x i - b.A j i)) : kˣ) : k) •
        Uq.F k q (RootDatum.rootLattice C) j • vac b V C hC hd q hq x j' := by
  rw [← mul_smul, Uq.K_mul_F, smul_assoc, mul_smul, K_root_smul_vac, LatticeDatum.pairing_root,
    hC i j, smul_comm (Uq.F k q (RootDatum.rootLattice C) j), smul_smul, ← Units.val_mul,
    ← zpow_add]
  congr 3
  ring

/-- On a generator of a copy of `L_q(x)` in the deformation, `E_i F_i` acts by the quantum
integer `[x i]` at `q_i = q ^ d i`, the deformation of the integer `x i` by which `e i f i` acts
on a primitive vector of weight `x` of `V`. -/
theorem E_smul_F_smul_vac (x : ι → ℤ)
    (j' : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) (i : ι) :
    Uq.E k q (RootDatum.rootLattice C) i •
        Uq.F k q (RootDatum.rootLattice C) i • vac b V C hC hd q hq x j' =
      qInt (q ^ C.d i) (x i) • vac b V C hC hd q hq x j' := by
  have h := Uq.E_smul_F_smul_sub hq (i := i) (m := x i) (x := vac b V C hC hd q hq x j')
    (Uq.mem_rootEigenspace.mpr (K_root_smul_vac b V C hC hd q hq x j' i))
  rwa [E_smul_vac, smul_zero, sub_zero] at h

/-- The generators of the summands of the deformation are not zero. -/
theorem vac_ne_zero (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) :
    vac b V C hC hd q hq x j ≠ 0 := by
  classical
  intro h
  have h1 : DirectSum.component (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
      (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x
      (toDirectSum b V C hC hd q hq (vac b V C hC hd q hq x j)) j = 0 := by
    rw [h, map_zero, map_zero]
    rfl
  rw [vac, LinearEquiv.apply_symm_apply, DirectSum.component.lof_self, Pi.single_eq_same] at h1
  exact simpleVac_ne_zero q (RootDatum.rootLattice C) (C.weight x) h1

/-- When `x j ≠ 0`, the vector `F_j` of a generator of a copy of `L_q(x)` is not zero, so the
scalars by which the elements `K_i` act on it are determined. -/
theorem F_smul_vac_ne_zero {x : ι → ℤ}
    (j' : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) {j : ι} (hx : x j ≠ 0) :
    Uq.F k q (RootDatum.rootLattice C) j • vac b V C hC hd q hq x j' ≠ 0 := by
  intro h
  have h1 := E_smul_F_smul_vac b V C hC hd q hq x j' j
  rw [h, smul_zero] at h1
  exact (smul_ne_zero (qInt_ne_zero (q ^ C.d j) (Uq.pow_d_zpow_eq_one hq j) hx)
    (vac_ne_zero b V C hC hd q hq x j')) h1.symm

/-- With the transposed entry this is false: if `b.A i j ≠ b.A j i`, as for the two simple roots
of `B₂` or `G₂`, and `x j ≠ 0`, then `K_i` does not multiply `F_j` of a generator of a copy of
`L_q(x)` by `q_i ^ (x i - b.A i j)`. -/
theorem K_root_smul_F_smul_vac_ne {x : ι → ℤ}
    (j' : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) {i j : ι} (hx : x j ≠ 0)
    (hA : b.A i j ≠ b.A j i) :
    Uq.K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i) •
        Uq.F k q (RootDatum.rootLattice C) j • vac b V C hC hd q hq x j' ≠
      ((q ^ ((C.d i : ℤ) * (x i - b.A i j)) : kˣ) : k) •
        Uq.F k q (RootDatum.rootLattice C) j • vac b V C hC hd q hq x j' := by
  rw [K_root_smul_F_smul_vac]
  intro h
  have h1 := smul_left_injective k (F_smul_vac_ne_zero b V C hC hd q hq j' hx) h
  have h2 : (q ^ C.d i) ^ (b.A i j - b.A j i) = 1 := by
    have h3 : q ^ ((C.d i : ℤ) * (x i - b.A j i)) = q ^ ((C.d i : ℤ) * (x i - b.A i j)) :=
      Units.ext h1
    rw [← zpow_natCast, ← zpow_mul, show (C.d i : ℤ) * (b.A i j - b.A j i) =
      (C.d i : ℤ) * (x i - b.A j i) - (C.d i : ℤ) * (x i - b.A i j) by ring, zpow_sub, h3,
      mul_inv_cancel]
  exact hA (sub_eq_zero.mp (Uq.pow_d_zpow_eq_one hq i _ h2))

end Lowering

/-! ### The deformation of a trivial module -/

section Trivial

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V] [LieModule.IsTrivial L V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V] in
/-- In a trivial module every vector is primitive of weight zero. -/
theorem primitiveVectorSpace_zero_of_isTrivial : b.primitiveVectorSpace V 0 = ⊤ := by
  rw [eq_top_iff]
  intro v _
  exact ⟨fun i => LieModule.IsTrivial.trivial _ _, fun i => by
    rw [LieModule.IsTrivial.trivial]
    simp⟩

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V] in
/-- A trivial module has no primitive vector of a weight other than zero. -/
theorem primitiveVectorSpace_eq_bot_of_isTrivial (x : ι → ℤ) (hx : x ≠ 0) :
    b.primitiveVectorSpace V x = ⊥ := by
  rw [eq_bot_iff]
  rintro v ⟨-, hv⟩
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hcon
    exact hx (funext fun i => by simpa using fun h => hcon ⟨i, h⟩)
  have h := hv i
  rw [LieModule.IsTrivial.trivial] at h
  rcases smul_eq_zero.mp h.symm with h | h
  · exact absurd (by exact_mod_cast h) hi
  · exact h

/-- The deformation of a trivial module `V` is the sum of as many copies of the module
`L_q(0)` as the dimension of `V`. -/
theorem nonempty_deformation_equiv_of_isTrivial :
    Nonempty (deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      (Fin (Module.finrank ℂ V) → SimpleModule q (RootDatum.rootLattice C) (C.weight 0))) := by
  obtain ⟨e⟩ := nonempty_deformation_equiv b V C hC hd q hq 0 fun x hx => by
    rw [primitiveVectorSpace_eq_bot_of_isTrivial b V x hx, finrank_bot]
  have h : Module.finrank ℂ (b.primitiveVectorSpace V 0) = Module.finrank ℂ V := by
    rw [primitiveVectorSpace_zero_of_isTrivial, finrank_top]
  exact ⟨e.trans (LinearEquiv.funCongrLeft _ _ (finCongr h.symm))⟩

omit [Finite ι] in
/-- The module `L_q(0)` is a trivial module of the quantum group: the `E i` and the `F i` act
on it by zero and the `K μ` by the identity. -/
theorem smul_simpleModule_zero (m : SimpleModule q (RootDatum.rootLattice C) (C.weight 0)) :
    (∀ i, Uq.E k q (RootDatum.rootLattice C) i • m = 0) ∧
      (∀ i, Uq.F k q (RootDatum.rootLattice C) i • m = 0) ∧
      ∀ μ, Uq.K k q (RootDatum.rootLattice C) μ • m = m := by
  have hm : m ∈ Submodule.span k {simpleVac q (RootDatum.rootLattice C) (C.weight 0)} := by
    rw [span_simpleVac_zero]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hm
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [smul_comm, E_smul_simpleVac, smul_zero]
  · have h := F_pow_smul_simpleVac (q := q) (R := RootDatum.rootLattice C) (wt := C.weight 0)
      (i := i) (n := 0) (by simp)
    rw [zero_add, pow_one] at h
    rw [smul_comm, h, smul_zero]
  · rw [smul_comm, K_smul_simpleVac]
    simp

/-- The deformation of a trivial module is a trivial module of the quantum group: the `E i` and
the `F i` act on it by zero and the `K μ` by the identity. -/
theorem smul_deformation_of_isTrivial (m : deformation b V C hC hd q hq) :
    (∀ i, Uq.E k q (RootDatum.rootLattice C) i • m = 0) ∧
      (∀ i, Uq.F k q (RootDatum.rootLattice C) i • m = 0) ∧
      ∀ μ, Uq.K k q (RootDatum.rootLattice C) μ • m = m := by
  obtain ⟨e⟩ := nonempty_deformation_equiv_of_isTrivial b V C hC hd q hq
  have key : ∀ u : Uq k q (RootDatum.rootLattice C), u • m = e.symm (fun j => u • e m j) := by
    intro u
    rw [← Pi.smul_def, ← map_smul, LinearEquiv.symm_apply_apply]
  refine ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩
  · rw [key]
    simp only [(smul_simpleModule_zero C q _).1]
    exact map_zero _
  · rw [key]
    simp only [(smul_simpleModule_zero C q _).2.1]
    exact map_zero _
  · rw [key]
    simp only [(smul_simpleModule_zero C q _).2.2]
    exact LinearEquiv.symm_apply_apply _ _

/-- The deformation of a trivial module `V` has the dimension of `V`: the module `L_q(0)` is a
line. -/
theorem finrank_deformation_of_isTrivial :
    Module.finrank k (deformation b V C hC hd q hq) = Module.finrank ℂ V := by
  have h1 : Module.finrank k (SimpleModule q (RootDatum.rootLattice C) (C.weight 0)) = 1 := by
    rw [← finrank_top (R := k), ← span_simpleVac_zero]
    exact finrank_span_singleton (simpleVac_ne_zero _ _ _)
  have : Module.Finite k (SimpleModule q (RootDatum.rootLattice C) (C.weight 0)) :=
    Module.finite_of_finrank_pos (by rw [h1]; exact Nat.one_pos)
  obtain ⟨e⟩ := nonempty_deformation_equiv_of_isTrivial b V C hC hd q hq
  rw [(e.restrictScalars k).finrank_eq, Module.finrank_pi_fintype]
  simp [h1]

end Trivial

/-! ### Primitive vectors: the link with Mathlib, dominance, isomorphic modules -/

section Primitive

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V] in
/-- The link with Mathlib: a nonzero vector is primitive of weight `x` exactly when, for every
`i`, it is a primitive vector of eigenvalue `x i` for the `sl₂`-triple `h i`, `e i`, `f i`. -/
theorem mem_primitiveVectorSpace_iff_hasPrimitiveVectorWith {x : ι → ℤ} {v : V} (hv : v ≠ 0) :
    v ∈ b.primitiveVectorSpace V x ↔ ∀ i, (b.sl2 i).HasPrimitiveVectorWith v (x i : ℂ) :=
  ⟨fun h i => ⟨hv, h.2 i, h.1 i⟩, fun h => ⟨fun i => (h i).lie_e, fun i => (h i).lie_h⟩⟩

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] in
/-- In a module of finite dimension the weight of a nonzero primitive vector is dominant: only
the modules `L_q(x)` with all `x i ≥ 0` occur in a deformation. -/
theorem nonneg_of_primitiveVectorSpace_ne_bot {x : ι → ℤ} (h : b.primitiveVectorSpace V x ≠ ⊥)
    (i : ι) : 0 ≤ x i := by
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨n, hn⟩ :=
    ((mem_primitiveVectorSpace_iff_hasPrimitiveVectorWith b V hv0).mp hv i).exists_nat
  have h1 : x i = (n : ℤ) := by exact_mod_cast hn
  rw [h1]
  exact Int.natCast_nonneg n

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] [FiniteDimensional ℂ V] in
/-- Isomorphic modules have spaces of primitive vectors of the same dimensions. -/
theorem finrank_primitiveVectorSpace_congr {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule L W] [LieModule ℂ L W] (e : V ≃ₗ⁅ℂ,L⁆ W) (x : ι → ℤ) :
    Module.finrank ℂ (b.primitiveVectorSpace V x) =
      Module.finrank ℂ (b.primitiveVectorSpace W x) := by
  have hmap : ∀ (y : L) (v : V), e ⁅y, v⁆ = ⁅y, e v⁆ := fun y v =>
    LieModuleHom.map_lie (e : V →ₗ⁅ℂ,L⁆ W) y v
  have hsymm : ∀ (y : L) (w : W), e.symm ⁅y, w⁆ = ⁅y, e.symm w⁆ := fun y w =>
    LieModuleHom.map_lie (e.symm : W →ₗ⁅ℂ,L⁆ V) y w
  have h : (b.primitiveVectorSpace V x).map (e.toLinearEquiv : V →ₗ[ℂ] W) =
      b.primitiveVectorSpace W x := by
    ext w
    constructor
    · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
      refine ⟨fun i => ?_, fun i => ?_⟩
      · show ⁅b.e i, e v⁆ = 0
        rw [← hmap, h1 i, map_zero]
      · show ⁅b.h i, e v⁆ = (x i : ℂ) • e v
        rw [← hmap, h2 i, map_smul]
    · rintro ⟨h1, h2⟩
      refine ⟨e.symm w, ⟨fun i => ?_, fun i => ?_⟩, e.apply_symm_apply w⟩
      · rw [← hsymm, h1 i, map_zero]
      · rw [← hsymm, h2 i, map_smul]
  rw [← h]
  exact (LinearEquiv.finrank_map_eq e.toLinearEquiv _).symm

/-- The deformation depends on the module only up to isomorphism. -/
theorem nonempty_deformation_equiv_of_lieModuleEquiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    [LieRingModule L W] [LieModule ℂ L W] [FiniteDimensional ℂ W] (e : V ≃ₗ⁅ℂ,L⁆ W) :
    Nonempty (deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      deformation b W C hC hd q hq) :=
  ⟨DFinsupp.mapRange.linearEquiv fun x =>
    LinearEquiv.funCongrLeft (Uq k q (RootDatum.rootLattice C))
      (SimpleModule q (RootDatum.rootLattice C) (C.weight x))
      (finCongr (finrank_primitiveVectorSpace_congr b V e x).symm)⟩

end Primitive

/-! ### The deformation is of type 1 -/

section TypeOne

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The deformation of a module is a module of type 1: it is the sum of its weight spaces at
the integral weights. -/
theorem isTypeOne_deformation :
    IsTypeOne q (RootDatum.rootLattice C) (deformation b V C hC hd q hq) := by
  classical
  have key : ∀ (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)))
      (s : SimpleModule q (RootDatum.rootLattice C) (C.weight x)),
      (toDirectSum b V C hC hd q hq).symm (DirectSum.lof (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
        (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
          SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x (Pi.single j s)) ∈
      ⨆ (wt : (ι →₀ ℤ) →+ ℤ)
        (_ : ∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i)),
        weightSpace q (RootDatum.rootLattice C) (deformation b V C hC hd q hq) wt := by
    intro x j s
    let φ : SimpleModule q (RootDatum.rootLattice C) (C.weight x)
        →ₗ[Uq k q (RootDatum.rootLattice C)] deformation b V C hC hd q hq :=
      (toDirectSum b V C hC hd q hq).symm.toLinearMap ∘ₗ
        (DirectSum.lof (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
          (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
            SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x) ∘ₗ
        LinearMap.single (Uq k q (RootDatum.rootLattice C))
          (fun _ => SimpleModule q (RootDatum.rootLattice C) (C.weight x)) j
    have hφ : ∀ wt : (ι →₀ ℤ) →+ ℤ,
        (weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) wt).map (φ.restrictScalars k) ≤
        weightSpace q (RootDatum.rootLattice C) (deformation b V C hC hd q hq) wt := by
      rintro wt _ ⟨s, hs, rfl⟩ μ
      show Uq.K k q (RootDatum.rootLattice C) μ • φ s = ((q ^ wt μ : kˣ) : k) • φ s
      rw [← map_smul, hs μ, ← algebraMap_smul (Uq k q (RootDatum.rootLattice C)), map_smul,
        algebraMap_smul]
    have hs : s ∈ ⨆ (wt : (ι →₀ ℤ) →+ ℤ)
        (_ : ∀ i, (C.d i : ℤ) ∣ wt ((RootDatum.rootLattice C).root i)),
        weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) wt := by
      have h := isTypeOne_simpleModule (q := q) (C := C) x
      rw [isTypeOne_iff_iSup] at h
      rw [h]
      exact Submodule.mem_top
    have hmap := Submodule.mem_map_of_mem (f := φ.restrictScalars k) hs
    simp only [Submodule.map_iSup] at hmap
    exact (iSup₂_mono fun wt _ => hφ wt) hmap
  rw [isTypeOne_iff_iSup]
  rw [eq_top_iff]
  intro m _
  rw [← (toDirectSum b V C hC hd q hq).symm_apply_apply m]
  induction toDirectSum b V C hC hd q hq m using DirectSum.induction_on with
  | zero =>
    rw [map_zero]
    exact Submodule.zero_mem _
  | add a a' ha ha' =>
    rw [map_add]
    exact Submodule.add_mem _ ha ha'
  | of x f =>
    rw [← Finset.univ_sum_single f, map_sum, map_sum]
    exact Submodule.sum_mem _ fun j _ => key x j (f j)

end TypeOne

/-! ### The primitive vectors of the deformation: the multiplicities are those of the module -/

section Multiplicity

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The space of primitive vectors of weight `x` of a module `M` of the quantum group: the
vectors of weight `x` that are killed by all `E i`. -/
def primitiveSpace (M : Type*) [AddCommGroup M] [Module k M]
    [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] (x : ι → ℤ) : Submodule k M where
  carrier := {m | (∀ i, Uq.E k q (RootDatum.rootLattice C) i • m = 0) ∧
    m ∈ weightSpace q (RootDatum.rootLattice C) M (C.weight x)}
  add_mem' := by
    rintro m m' ⟨h1, h2⟩ ⟨h1', h2'⟩
    exact ⟨fun i => by rw [smul_add, h1 i, h1' i, add_zero], Submodule.add_mem _ h2 h2'⟩
  zero_mem' := ⟨fun i => smul_zero _, Submodule.zero_mem _⟩
  smul_mem' := by
    rintro c m ⟨h1, h2⟩
    exact ⟨fun i => by rw [smul_comm, h1 i, smul_zero], Submodule.smul_mem _ c h2⟩

omit [Fintype ι] [DecidableEq ι] in
/-- A homomorphism of modules of the quantum group maps primitive vectors of weight `x` to
primitive vectors of weight `x`. -/
theorem map_mem_primitiveSpace {M M' : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [AddCommGroup M'] [Module k M']
    [Module (Uq k q (RootDatum.rootLattice C)) M']
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M']
    (φ : M →ₗ[Uq k q (RootDatum.rootLattice C)] M') {x : ι → ℤ} {m : M}
    (hm : m ∈ primitiveSpace C q M x) : φ m ∈ primitiveSpace C q M' x :=
  ⟨fun i => by rw [← map_smul, hm.1 i, map_zero], map_mem_weightSpace φ hm.2⟩

/-- The simple module `L_q(y)` has no primitive vectors of a weight `x ≠ y`. -/
theorem primitiveSpace_simpleModule_eq_bot (hfin : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) {x y : ι → ℤ} (hxy : x ≠ y) :
    primitiveSpace C q (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) x = ⊥ := by
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hfin)
  rw [eq_bot_iff]
  intro v hv
  rw [Submodule.mem_bot]
  by_contra hv0
  -- the weight `x` is a weight of `L_q(y)`
  have hne : weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) (C.weight x) ≠ ⊥ :=
    fun h => hv0 ((Submodule.mem_bot k).mp (h ▸ hv.2))
  obtain ⟨ν, hν⟩ := Uq.exists_of_weightSpace_ne_bot hq
    (K_smul_simpleVac q (RootDatum.rootLattice C) _)
    (E_smul_simpleVac q (RootDatum.rootLattice C) _)
    (span_simpleVac q (RootDatum.rootLattice C) _) hne
  -- `v` generates the simple module, so the weight `y` lies below `x`
  have := isSimpleModule_simpleModule (q := q) (R := RootDatum.rootLattice C)
    (wt := C.weight y) hsep
  have hspan : Submodule.span (Uq k q (RootDatum.rootLattice C)) {v} = ⊤ :=
    (eq_bot_or_eq_top _).resolve_left fun h =>
      hv0 ((Submodule.span_singleton_eq_bot).mp h)
  have hne' : weightSpace q (RootDatum.rootLattice C)
      (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) (C.weight y) ≠ ⊥ := by
    intro h
    have hmem : simpleVac q (RootDatum.rootLattice C) (C.weight y) ∈
        weightSpace q (RootDatum.rootLattice C)
          (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) (C.weight y) :=
      K_smul_simpleVac q (RootDatum.rootLattice C) (C.weight y)
    rw [h, Submodule.mem_bot] at hmem
    exact simpleVac_ne_zero _ _ _ hmem
  obtain ⟨ν', hν'⟩ := Uq.exists_of_weightSpace_ne_bot hq hv.2 hv.1 hspan hne'
  have h3 : C.toWeight (fun i => ((ν.count i : ℤ) + (ν'.count i : ℤ))) = C.toWeight 0 := by
    have h4 : (fun i => ((ν.count i : ℤ) + (ν'.count i : ℤ))) =
        (fun i => (ν.count i : ℤ)) + fun i => (ν'.count i : ℤ) := rfl
    rw [h4, C.toWeight_add, C.toWeight_zero]
    have h5 : x = x - C.toWeight (fun i => (ν'.count i : ℤ)) -
        C.toWeight (fun i => (ν.count i : ℤ)) := by rw [← hν', ← hν]
    have h6 := sub_eq_zero.mpr h5
    rw [← h6]
    abel
  have h4 := hfin.toWeight_injective h3
  have h5 : (fun i => (ν.count i : ℤ)) = 0 := by
    funext i
    have h6 := congrFun h4 i
    simp only [Pi.zero_apply] at h6 ⊢
    omega
  rw [h5, C.toWeight_zero, sub_zero] at hν
  exact hxy hν

/-- The primitive vectors of weight `x` of the simple module `L_q(x)` are the multiples of its
generator. -/
theorem primitiveSpace_simpleModule_self (hfin : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (x : ι → ℤ) :
    primitiveSpace C q (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x =
      Submodule.span k {simpleVac q (RootDatum.rootLattice C) (C.weight x)} := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    ⟨E_smul_simpleVac q (RootDatum.rootLattice C) _,
      K_smul_simpleVac q (RootDatum.rootLattice C) _⟩))
  rw [← Uq.weightSpace_highest_eq_span hfin hq (K_smul_simpleVac q (RootDatum.rootLattice C) _)
    (E_smul_simpleVac q (RootDatum.rootLattice C) _)
    (span_simpleVac q (RootDatum.rootLattice C) _)]
  exact hv.2

/-- The `j`-th coordinate in the copies of `L_q(x)` of the deformation, a homomorphism of
modules of the quantum group. -/
noncomputable def coord (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) :
    deformation b V C hC hd q hq →ₗ[Uq k q (RootDatum.rootLattice C)]
      SimpleModule q (RootDatum.rootLattice C) (C.weight x) :=
  LinearMap.proj j ∘ₗ DirectSum.component (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
    (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
      SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x ∘ₗ
    (toDirectSum b V C hC hd q hq).toLinearMap

omit [DecidableEq ι] in
/-- A vector of the deformation is determined by its coordinates. -/
theorem ext_coord {m m' : deformation b V C hC hd q hq}
    (h : ∀ x j, coord b V C hC hd q hq x j m = coord b V C hC hd q hq x j m') : m = m' := by
  refine (toDirectSum b V C hC hd q hq).injective (DirectSum.ext_component
    (Uq k q (RootDatum.rootLattice C)) fun x => funext fun j => h x j)

omit [DecidableEq ι] in
/-- The coordinates of the generators of the summands. -/
theorem coord_vac (x : ι → ℤ) (j j' : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) :
    coord b V C hC hd q hq x j (vac b V C hC hd q hq x j') =
      if j = j' then simpleVac q (RootDatum.rootLattice C) (C.weight x) else 0 := by
  classical
  show (DirectSum.component (Uq k q (RootDatum.rootLattice C)) (ι → ℤ) _ x
    (toDirectSum b V C hC hd q hq (vac b V C hC hd q hq x j'))) j = _
  rw [vac, LinearEquiv.apply_symm_apply, DirectSum.component.lof_self, Pi.single_apply]

omit [DecidableEq ι] in
/-- The coordinates of a generator in the copies of another weight vanish. -/
theorem coord_vac_of_ne {x y : ι → ℤ} (hxy : x ≠ y)
    (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)))
    (j' : Fin (Module.finrank ℂ (b.primitiveVectorSpace V y))) :
    coord b V C hC hd q hq x j (vac b V C hC hd q hq y j') = 0 := by
  classical
  show (DirectSum.component (Uq k q (RootDatum.rootLattice C)) (ι → ℤ) _ x
    (toDirectSum b V C hC hd q hq (vac b V C hC hd q hq y j'))) j = _
  rw [vac, LinearEquiv.apply_symm_apply, DirectSum.component.of, dif_neg (Ne.symm hxy)]
  rfl

/-- The primitive vectors of weight `x` of the deformation of `V` are the combinations of the
generators of its copies of `L_q(x)`. -/
theorem primitiveSpace_deformation (hfin : C.IsFiniteType) (x : ι → ℤ) :
    primitiveSpace C q (deformation b V C hC hd q hq) x =
      Submodule.span k (Set.range (vac b V C hC hd q hq x)) := by
  refine le_antisymm (fun m hm => ?_) (Submodule.span_le.mpr ?_)
  · -- the coordinates in `L_q(x)` are multiples of the generator
    have h1 : ∀ j, ∃ c : k, c • simpleVac q (RootDatum.rootLattice C) (C.weight x) =
        coord b V C hC hd q hq x j m := fun j =>
      Submodule.mem_span_singleton.mp (primitiveSpace_simpleModule_self C q hfin hq x ▸
        map_mem_primitiveSpace C q (coord b V C hC hd q hq x j) hm)
    choose c hc using h1
    have h2 : m = ∑ j, c j • vac b V C hC hd q hq x j := by
      refine ext_coord b V C hC hd q hq fun y j => ?_
      rw [map_sum]
      by_cases hxy : y = x
      · subst hxy
        rw [← hc j]
        simp only [LinearMap.map_smul_of_tower, coord_vac, smul_ite, smul_zero]
        rw [Finset.sum_ite_eq Finset.univ j, if_pos (Finset.mem_univ j)]
      · have h3 : coord b V C hC hd q hq y j m ∈ primitiveSpace C q
            (SimpleModule q (RootDatum.rootLattice C) (C.weight y)) x :=
          map_mem_primitiveSpace C q (coord b V C hC hd q hq y j) hm
        rw [primitiveSpace_simpleModule_eq_bot C q hfin hq (Ne.symm hxy), Submodule.mem_bot] at h3
        rw [h3]
        refine (Finset.sum_eq_zero fun j' _ => ?_).symm
        rw [LinearMap.map_smul_of_tower, coord_vac_of_ne b V C hC hd q hq hxy, smul_zero]
    rw [h2]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · rintro _ ⟨j, rfl⟩
    exact ⟨E_smul_vac b V C hC hd q hq x j, K_smul_vac b V C hC hd q hq x j⟩

/-- **The multiplicities of the deformation are those of the module**: for every weight `x`
the primitive vectors of weight `x` of the deformation of `V` form a space of the dimension of
the space of primitive vectors of weight `x` of `V`. -/
theorem finrank_primitiveSpace_deformation (hfin : C.IsFiniteType) (x : ι → ℤ) :
    Module.finrank k (primitiveSpace C q (deformation b V C hC hd q hq) x) =
      Module.finrank ℂ (b.primitiveVectorSpace V x) := by
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hfin)
  have hli : LinearIndependent k (vac b V C hC hd q hq x) := by
    refine Fintype.linearIndependent_iff.mpr fun g hg j => ?_
    have h1 := congrArg (coord b V C hC hd q hq x j) hg
    rw [map_sum, map_zero] at h1
    simp only [LinearMap.map_smul_of_tower, coord_vac, smul_ite, smul_zero] at h1
    rw [Finset.sum_ite_eq Finset.univ j] at h1
    simp only [Finset.mem_univ, if_true] at h1
    exact (smul_eq_zero.mp h1).resolve_right (simpleVac_ne_zero _ _ _)
  rw [primitiveSpace_deformation b V C hC hd q hq hfin x, finrank_span_eq_card hli,
    Fintype.card_fin]

end Multiplicity

/-! ### The deformation is a semisimple module of finite dimension -/

section Summands

variable {ι L : Type*} [Finite ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L} (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

omit [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] in
/-- A module of finite dimension has primitive vectors of finitely many weights only: the
deformation has finitely many nonzero summands. -/
theorem finite_primitiveVectorSpace_ne_bot :
    {x : ι → ℤ | b.primitiveVectorSpace V x ≠ ⊥}.Finite := by
  have h1 : ∀ i : ι, {n : ℤ | (LieModule.toEnd ℂ L V (b.h i)).HasEigenvalue (n : ℂ)}.Finite :=
    fun i => (Module.End.finite_hasEigenvalue (LieModule.toEnd ℂ L V (b.h i))).preimage
      Int.cast_injective.injOn
  refine (Set.Finite.pi' h1).subset fun x hx i => ?_
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hx
  exact Module.End.hasEigenvalue_of_hasEigenvector
    ⟨Module.End.mem_eigenspace_iff.mpr (hv.2 i), hv0⟩

attribute [local instance low] Classical.propDecidable in
/-- The inclusion of the `j`-th copy of `L_q(x)` in the deformation, a homomorphism of modules
of the quantum group. -/
noncomputable def incl (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) :
    SimpleModule q (RootDatum.rootLattice C) (C.weight x)
      →ₗ[Uq k q (RootDatum.rootLattice C)] deformation b V C hC hd q hq :=
  (toDirectSum b V C hC hd q hq).symm.toLinearMap ∘ₗ
    DirectSum.lof (Uq k q (RootDatum.rootLattice C)) (ι → ℤ)
      (fun x => Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
        SimpleModule q (RootDatum.rootLattice C) (C.weight x)) x ∘ₗ
    LinearMap.single (Uq k q (RootDatum.rootLattice C))
      (fun _ => SimpleModule q (RootDatum.rootLattice C) (C.weight x)) j

/-- The inclusion of a copy of `L_q(x)` maps the generator of `L_q(x)` to the generator of the
copy. -/
theorem incl_simpleVac (x : ι → ℤ) (j : Fin (Module.finrank ℂ (b.primitiveVectorSpace V x))) :
    incl b V C hC hd q hq x j (simpleVac q (RootDatum.rootLattice C) (C.weight x)) =
      vac b V C hC hd q hq x j :=
  rfl

/-- The deformation is the sum of its copies of the modules `L_q(x)`. -/
theorem iSup_range_incl :
    ⨆ p : (x : ι → ℤ) × Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)),
      LinearMap.range (incl b V C hC hd q hq p.1 p.2) = ⊤ := by
  rw [eq_top_iff, ← span_vac b V C hC hd q hq, Submodule.span_le]
  rintro _ ⟨p, rfl⟩
  exact Submodule.mem_iSup_of_mem p ⟨_, incl_simpleVac b V C hC hd q hq p.1 p.2⟩

end Summands

section Semisimple

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

omit [DecidableEq ι] in
/-- For a Cartan datum of finite type and `q` not a root of unity the deformation is a
semisimple module: the sum of its copies of the simple modules `L_q(x)`. -/
theorem isSemisimpleModule_deformation (hfin : C.IsFiniteType) :
    IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) (deformation b V C hC hd q hq) := by
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hfin)
  refine isSemisimpleModule_of_isSemisimpleModule_submodule' (fun p => ?_)
    (iSup_range_incl b V C hC hd q hq)
  have := isSimpleModule_simpleModule (q := q) (R := RootDatum.rootLattice C)
    (wt := C.weight p.1) hsep
  exact IsSemisimpleModule.range _

/-- For a Cartan datum of finite type and `q` not a root of unity the deformation of a module
of finite dimension has finite dimension. -/
theorem finiteDimensional_deformation (hfin : C.IsFiniteType) :
    FiniteDimensional k (deformation b V C hC hd q hq) := by
  -- the copies of the modules `L_q(x)`, as subspaces
  let N : (x : ι → ℤ) → Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)) →
      Submodule k (deformation b V C hC hd q hq) := fun x j =>
    LinearMap.range ((incl b V C hC hd q hq x j).restrictScalars k)
  have hN : ∀ x j, FiniteDimensional k (N x j) := by
    intro x j
    have hx : C.IsDominant x := fun i => nonneg_of_primitiveVectorSpace_ne_bot b V (x := x)
      (fun h => by
        have h0 : Module.finrank ℂ (b.primitiveVectorSpace V x) = 0 := by rw [h, finrank_bot]
        exact (Fin.cast h0 j).elim0) i
    have := finiteDimensional_simpleModule (k := k) (q := q) hfin hq hx
    exact LinearMap.finiteDimensional_range _
  have hfinite := finite_primitiveVectorSpace_ne_bot b V
  have : Finite {x : ι → ℤ | b.primitiveVectorSpace V x ≠ ⊥} := hfinite.to_subtype
  have htop : (⊤ : Submodule k (deformation b V C hC hd q hq)) ≤
      ⨆ x : {x : ι → ℤ | b.primitiveVectorSpace V x ≠ ⊥}, ⨆ j, N x.1 j := by
    intro m _
    have hm : m ∈ ⨆ p : (x : ι → ℤ) × Fin (Module.finrank ℂ (b.primitiveVectorSpace V x)),
        LinearMap.range (incl b V C hC hd q hq p.1 p.2) := by
      rw [iSup_range_incl]
      exact Submodule.mem_top
    refine Submodule.iSup_induction _ (motive := fun m => m ∈
      (⨆ x : {x : ι → ℤ | b.primitiveVectorSpace V x ≠ ⊥}, ⨆ j, N x.1 j :
        Submodule k (deformation b V C hC hd q hq))) hm ?_ (Submodule.zero_mem _)
      (fun _ _ h h' => Submodule.add_mem _ h h')
    rintro ⟨x, j⟩ _ ⟨s, rfl⟩
    have hx : b.primitiveVectorSpace V x ≠ ⊥ := fun h => by
      have h0 : Module.finrank ℂ (b.primitiveVectorSpace V x) = 0 := by rw [h, finrank_bot]
      exact (Fin.cast h0 j).elim0
    exact Submodule.mem_iSup_of_mem (⟨x, hx⟩ : {x : ι → ℤ | b.primitiveVectorSpace V x ≠ ⊥})
      (Submodule.mem_iSup_of_mem j ⟨s, rfl⟩)
  have h1 : FiniteDimensional k (⨆ x : {x : ι → ℤ | b.primitiveVectorSpace V x ≠ ⊥},
      ⨆ j, N x.1 j : Submodule k (deformation b V C hC hd q hq)) := inferInstance
  have h2 : FiniteDimensional k (⊤ : Submodule k (deformation b V C hC hd q hq)) :=
    Submodule.finiteDimensional_of_le htop
  exact LinearEquiv.finiteDimensional (Submodule.topEquiv (R := k)
    (M := deformation b V C hC hd q hq))

end Semisimple

/-! ### The deformation is determined by the multiplicities -/

section Unique

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

omit [Fintype ι] [DecidableEq ι] in
/-- Isomorphic modules of the quantum group have spaces of primitive vectors of the same
dimensions. -/
theorem finrank_primitiveSpace_congr {M M' : Type*} [AddCommGroup M] [Module k M]
    [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [AddCommGroup M'] [Module k M']
    [Module (Uq k q (RootDatum.rootLattice C)) M']
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M']
    (e : M ≃ₗ[Uq k q (RootDatum.rootLattice C)] M') (x : ι → ℤ) :
    Module.finrank k (primitiveSpace C q M x) = Module.finrank k (primitiveSpace C q M' x) := by
  refine LinearEquiv.finrank_eq
    (LinearEquiv.ofSubmodules (e.restrictScalars k) _ _ (Submodule.ext fun w => ?_))
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact map_mem_primitiveSpace C q e.toLinearMap hv
  · intro hw
    exact ⟨e.symm w, map_mem_primitiveSpace C q e.symm.toLinearMap hw, e.apply_symm_apply w⟩

/-- In a finite direct sum of simple modules `L_q(y j)` the primitive vectors of weight `x` form
a space whose dimension is the number of the `j` with `y j = x`. -/
theorem finrank_primitiveSpace_pi (hfin : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {n : ℕ} (y : Fin n → ι → ℤ) (x : ι → ℤ) :
    Module.finrank k (primitiveSpace C q
      ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (y j))) x) =
      Fintype.card {j // y j = x} := by
  have hsep := Uq.serreDatum_wt_ne_one (k := k) hq (LatticeDatum.separates_rootLattice C hfin)
  -- the generators of the summands of highest weight `x`
  let g : {j // y j = x} → (j : Fin n) → SimpleModule q (RootDatum.rootLattice C)
      (C.weight (y j)) := fun p =>
    Pi.single p.1 (simpleVac q (RootDatum.rootLattice C) (C.weight (y p.1)))
  have hg : ∀ (p : {j // y j = x}) (j : Fin n), g p j =
      if j = p.1 then simpleVac q (RootDatum.rootLattice C) (C.weight (y j)) else 0 := by
    intro p j
    by_cases hj : j = p.1
    · subst hj
      rw [if_pos rfl]
      exact Pi.single_eq_same _ _
    · rw [if_neg hj]
      exact Pi.single_eq_of_ne hj _
  have hspan : primitiveSpace C q
      ((j : Fin n) → SimpleModule q (RootDatum.rootLattice C) (C.weight (y j))) x =
      Submodule.span k (Set.range g) := by
    refine le_antisymm (fun m hm => ?_) (Submodule.span_le.mpr ?_)
    · rw [← Finset.univ_sum_single m]
      refine Submodule.sum_mem _ fun j _ => ?_
      have h1 : m j ∈ primitiveSpace C q
          (SimpleModule q (RootDatum.rootLattice C) (C.weight (y j))) x :=
        map_mem_primitiveSpace C q (LinearMap.proj j) hm
      by_cases hj : y j = x
      · subst hj
        rw [primitiveSpace_simpleModule_self C q hfin hq (y j)] at h1
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h1
        rw [← hc, Pi.single_smul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j, rfl⟩, rfl⟩)
      · rw [primitiveSpace_simpleModule_eq_bot C q hfin hq (Ne.symm hj),
          Submodule.mem_bot] at h1
        rw [h1, Pi.single_zero]
        exact Submodule.zero_mem _
    · rintro _ ⟨⟨j, hj⟩, rfl⟩
      subst hj
      exact map_mem_primitiveSpace C q (LinearMap.single (Uq k q (RootDatum.rootLattice C))
        (fun j => SimpleModule q (RootDatum.rootLattice C) (C.weight (y j))) j)
        (⟨E_smul_simpleVac q (RootDatum.rootLattice C) _,
          K_smul_simpleVac q (RootDatum.rootLattice C) _⟩ :
          simpleVac q (RootDatum.rootLattice C) (C.weight (y j)) ∈ primitiveSpace C q
            (SimpleModule q (RootDatum.rootLattice C) (C.weight (y j))) (y j))
  have hli : LinearIndependent k g := by
    refine Fintype.linearIndependent_iff.mpr fun c hc p => ?_
    have h1 := congrFun hc p.1
    rw [Finset.sum_apply, Finset.sum_eq_single p] at h1
    · rw [Pi.smul_apply, hg, if_pos rfl] at h1
      exact (smul_eq_zero.mp h1).resolve_right (simpleVac_ne_zero _ _ _)
    · intro p' _ hp'
      rw [Pi.smul_apply, hg, if_neg fun h => hp' (Subtype.ext h.symm), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ p) h
  rw [hspan, finrank_span_eq_card hli]

/-- **The deformation is determined by the multiplicities**: for a Cartan datum of finite type
and `q` not a root of unity, a semisimple module of finite dimension and type 1 of the quantum
group, in which the primitive vectors of each weight `x` form a space of the dimension of the
space of primitive vectors of weight `x` of `V`, is isomorphic to the deformation of `V`. -/
theorem nonempty_equiv_deformation_of_finrank_primitiveSpace (hfin : C.IsFiniteType)
    (M : Type*) [AddCommGroup M] [Module k M]
    [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]
    [IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) M]
    (hM : IsTypeOne q (RootDatum.rootLattice C) M)
    (h : ∀ x, Module.finrank k (primitiveSpace C q M x) =
      Module.finrank ℂ (b.primitiveVectorSpace V x)) :
    Nonempty (M ≃ₗ[Uq k q (RootDatum.rootLattice C)] deformation b V C hC hd q hq) := by
  have := finiteDimensional_deformation b V C hC hd q hq hfin
  have := isSemisimpleModule_deformation b V C hC hd q hq hfin
  obtain ⟨n, y, -, ⟨e⟩⟩ := exists_equiv_pi_simpleModule hfin hq hM
  obtain ⟨n', y', -, ⟨e'⟩⟩ := exists_equiv_pi_simpleModule hfin hq
    (isTypeOne_deformation b V C hC hd q hq)
  -- the two families of highest weights have the same multiplicities
  have hcard : ∀ x, Fintype.card {j // y j = x} = Fintype.card {j // y' j = x} := by
    intro x
    rw [← finrank_primitiveSpace_pi C q hfin hq y x, ← finrank_primitiveSpace_congr C q e x,
      h x, ← finrank_primitiveSpace_deformation b V C hC hd q hq hfin x,
      finrank_primitiveSpace_congr C q e' x, finrank_primitiveSpace_pi C q hfin hq y' x]
  let σ : Fin n ≃ Fin n' :=
    Equiv.ofFiberEquiv (f := y) (g := y') fun x => Fintype.equivOfCardEq (hcard x)
  have hσ : ∀ j, y' (σ j) = y j := Equiv.ofFiberEquiv_map _
  have hcast : ∀ {x x' : ι → ℤ}, x = x' →
      Nonempty (SimpleModule q (RootDatum.rootLattice C) (C.weight x)
        ≃ₗ[Uq k q (RootDatum.rootLattice C)]
          SimpleModule q (RootDatum.rootLattice C) (C.weight x')) := by
    rintro x _ rfl
    exact ⟨LinearEquiv.refl _ _⟩
  exact ⟨e ≪≫ₗ (LinearEquiv.piCongrRight fun j => (hcast (hσ j).symm).some) ≪≫ₗ
    LinearEquiv.piCongrLeft (Uq k q (RootDatum.rootLattice C))
      (fun j' => SimpleModule q (RootDatum.rootLattice C) (C.weight (y' j'))) σ ≪≫ₗ e'.symm⟩

/-- Over an algebraically closed field in which `2 ≠ 0` every module of finite dimension of the
quantum group is semisimple, so that the deformation of `V` is, up to isomorphism, the only
module of finite dimension and type 1 with the multiplicities of `V`. -/
theorem nonempty_equiv_deformation_of_isAlgClosed [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (hfin : C.IsFiniteType) (M : Type*) [AddCommGroup M]
    [Module k M] [Module (Uq k q (RootDatum.rootLattice C)) M]
    [IsScalarTower k (Uq k q (RootDatum.rootLattice C)) M] [FiniteDimensional k M]
    (hM : IsTypeOne q (RootDatum.rootLattice C) M)
    (h : ∀ x, Module.finrank k (primitiveSpace C q M x) =
      Module.finrank ℂ (b.primitiveVectorSpace V x)) :
    Nonempty (M ≃ₗ[Uq k q (RootDatum.rootLattice C)] deformation b V C hC hd q hq) := by
  have : IsSemisimpleModule (Uq k q (RootDatum.rootLattice C)) M :=
    Uq.isSemisimpleModule_of_finiteDimensional h2 hfin hq
      (addSubgroup_closure_range_single_one ι)
  exact nonempty_equiv_deformation_of_finrank_primitiveSpace b V C hC hd q hq hfin M hM h

/-- Two modules have isomorphic deformations exactly when their spaces of primitive vectors
have the same dimensions: the deformation remembers the highest weights and multiplicities of
the module, and nothing else. -/
theorem nonempty_deformation_equiv_iff (hfin : C.IsFiniteType)
    (W : Type*) [AddCommGroup W] [Module ℂ W]
    [LieRingModule L W] [LieModule ℂ L W] [FiniteDimensional ℂ W] :
    Nonempty (deformation b V C hC hd q hq ≃ₗ[Uq k q (RootDatum.rootLattice C)]
      deformation b W C hC hd q hq) ↔
      ∀ x, Module.finrank ℂ (b.primitiveVectorSpace V x) =
        Module.finrank ℂ (b.primitiveVectorSpace W x) := by
  constructor
  · rintro ⟨e⟩ x
    rw [← finrank_primitiveSpace_deformation b V C hC hd q hq hfin x,
      finrank_primitiveSpace_congr C q e x,
      finrank_primitiveSpace_deformation b W C hC hd q hq hfin x]
  · intro h
    exact ⟨DFinsupp.mapRange.linearEquiv fun x =>
      LinearEquiv.funCongrLeft (Uq k q (RootDatum.rootLattice C))
        (SimpleModule q (RootDatum.rootLattice C) (C.weight x)) (finCongr (h x).symm)⟩

end Unique

/-! ### Trivial modules of `sl₂` -/

section TrivialSl2

open Sl2Braiding

/-- The trivial module of dimension `n` of a Lie algebra: the space `ℂⁿ` on which every element
acts by zero. -/
def Triv (n : ℕ) : Type := Fin n → ℂ

namespace Triv

variable {n : ℕ} {L : Type*} [LieRing L]

noncomputable instance : AddCommGroup (Triv n) := inferInstanceAs (AddCommGroup (Fin n → ℂ))

noncomputable instance : Module ℂ (Triv n) := inferInstanceAs (Module ℂ (Fin n → ℂ))

instance : FiniteDimensional ℂ (Triv n) := inferInstanceAs (FiniteDimensional ℂ (Fin n → ℂ))

noncomputable instance : LieRingModule L (Triv n) where
  bracket _ _ := 0
  add_lie _ _ _ := (add_zero _).symm
  lie_add _ _ _ := (add_zero _).symm
  leibniz_lie _ _ _ := (add_zero _).symm

instance [LieAlgebra ℂ L] : LieModule ℂ L (Triv n) where
  smul_lie _ _ _ := (smul_zero _).symm
  lie_smul _ _ _ := (smul_zero _).symm

instance : LieModule.IsTrivial L (Triv n) := ⟨fun _ _ => rfl⟩

/-- The trivial module `Triv n` has dimension `n`. -/
theorem finrank_eq : Module.finrank ℂ (Triv n) = n :=
  Module.finrank_fin_fun ℂ

end Triv

/-- The Cartan datum of `sl₂` is of finite type. -/
theorem isFiniteType_datum : datum.IsFiniteType := by
  intro β hβ
  have h0 : β () ≠ 0 := fun h => hβ (funext fun _ => h)
  have h1 : datum.rootNorm β = 2 * β () ^ 2 := by
    simp [CartanDatum.rootNorm, CartanDatum.form, CartanDatum.toWeight, CartanDatum.simpleRoot,
      CartanDatum.rankOne]
    ring
  rw [h1]
  positivity

variable {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The deformation of the trivial module of dimension `n` of `sl₂` has dimension `n`: the
module `L_q(0)` occurs in it `n` times. -/
theorem finrank_deformation_triv (n : ℕ) :
    Module.finrank k (deformation (basis ℂ) (Triv n) datum cartan_datum datum_d q hq) = n := by
  rw [finrank_deformation_of_isTrivial (basis ℂ) (Triv n) datum cartan_datum datum_d q hq,
      Triv.finrank_eq]

/-- The deformation of the defining module `ℂ²` of `sl₂` is generated by one vector `v` with
`E v = 0` and `K v = q v`: the symmetrizer of `sl₂` is `1` and the highest weight is `ϖ`. -/
theorem K_smul_vac_sl2
    (j : Fin (Module.finrank ℂ ((basis ℂ).primitiveVectorSpace (Fin 2 → ℂ) fun _ => 1))) :
    Uq.K k q (RootDatum.rootLattice datum) ((RootDatum.rootLattice datum).root ()) •
        vac (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq (fun _ => 1) j =
      (q : k) • vac (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq (fun _ => 1) j := by
  rw [K_root_smul_vac]
  simp [CartanDatum.rankOne]

end TrivialSl2

/-! ### Quantum `sl₂` over the rational numbers at `q = 2` -/

section Rational

open Sl2Braiding Sl2Weyl

/-- The ground field of the quantum group need not be `ℂ`: over the rational numbers at
`q = 2` the deformation of the defining module `ℂ²` of `sl₂` has dimension two. -/
theorem finrank_deformation_sl2_rat :
    Module.finrank ℚ (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d unitTwo
      unitTwo_pow_ne_one) = 2 :=
  finrank_deformation_sl2 unitTwo unitTwo_pow_ne_one

/-- Over the rational numbers at `q = 2` the deformation of the trivial module of dimension
three of `sl₂` has dimension three. -/
theorem finrank_deformation_triv_rat :
    Module.finrank ℚ (deformation (basis ℂ) (Triv 3) datum cartan_datum datum_d unitTwo
      unitTwo_pow_ne_one) = 3 :=
  finrank_deformation_triv unitTwo unitTwo_pow_ne_one 3

/-- The Cartan datum of `sl₂` is admitted by the definition: with some proof that one of its
symmetrizers is `1`, the deformation of the defining module over the rational numbers at
`q = 2` has dimension two. -/
theorem exists_finrank_deformation_sl2_rat :
    ∃ hd, Module.finrank ℚ (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum hd unitTwo
      unitTwo_pow_ne_one) = 2 :=
  ⟨datum_d, finrank_deformation_sl2_rat⟩

/-- The Cartan datum of `sl₂` with the symmetrizer `2` has the Cartan matrix of `sl₂`. -/
theorem cartan_rankOne_two (i j : Unit) :
    (CartanDatum.rankOne 2 Nat.two_pos).cartan i j = (basis ℂ).A j i :=
  rfl

/-- The Cartan datum of `sl₂` with the symmetrizer `2`, whose quantum group is the one at
`q ^ 2`, is not admitted: none of its symmetrizers is `1`, so the definition gives no
deformation of the defining module for it. -/
theorem not_exists_finrank_deformation_rankOne_two :
    ¬ ∃ hd, Module.finrank ℚ (deformation (basis ℂ) (Fin 2 → ℂ)
      (CartanDatum.rankOne 2 Nat.two_pos) cartan_rankOne_two hd unitTwo
      unitTwo_pow_ne_one) = 2 := by
  rintro ⟨⟨i, hi⟩, -⟩
  exact absurd hi (show (2 : ℕ) ≠ 1 by decide)

end Rational

/-! ### A module of the same dimension that is not the deformation -/

section NotDeformation

open LieAlgebra Sl2Chevalley Sl2Braiding Sl2Weyl

variable {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- A module of the same dimension that is not the deformation: for `q` not a root of unity the
deformation of the defining module `ℂ²` of `sl₂` is not isomorphic to the deformation of the
trivial module of dimension two, although both have dimension two. -/
theorem not_nonempty_deformation_sl2_equiv_triv :
    ¬ Nonempty (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq
      ≃ₗ[Uq k q (RootDatum.rootLattice datum)]
        deformation (basis ℂ) (Triv 2) datum cartan_datum datum_d q hq) := by
  intro h
  have h1 := (nonempty_deformation_equiv_iff (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq
    isFiniteType_datum (Triv 2)).mp h fun _ => 1
  rw [finrank_primitiveVectorSpace_one, primitiveVectorSpace_eq_bot_of_isTrivial (basis ℂ) (Triv 2)
    (fun _ => 1) (fun h0 => one_ne_zero (congrFun h0 ())), finrank_bot] at h1
  exact one_ne_zero h1

/-- Over the rational numbers at `q = 2`: the deformations of the defining module of `sl₂` and
of its trivial module of dimension two are not isomorphic. -/
theorem not_nonempty_deformation_sl2_equiv_triv_rat :
    ¬ Nonempty (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d unitTwo
        unitTwo_pow_ne_one
      ≃ₗ[Uq ℚ unitTwo (RootDatum.rootLattice datum)]
        deformation (basis ℂ) (Triv 2) datum cartan_datum datum_d unitTwo unitTwo_pow_ne_one) :=
  not_nonempty_deformation_sl2_equiv_triv unitTwo unitTwo_pow_ne_one

end NotDeformation

/-! ### The simple modules of `sl₂` of all dimensions -/

section Irrep

open Sl2Braiding

variable (n : ℕ)

/-- Primitive vectors of the module `V(n)` of dimension `n + 1` of `sl₂`: the vector `v` is
primitive of weight `x` exactly when all its coordinates after the first vanish, and `v₀ = 0` or
`x = n`. -/
theorem mem_primitiveVectorSpace_irrep_iff (x : Unit → ℤ) (v : Irrep ℂ n) :
    v ∈ (basis ℂ).primitiveVectorSpace (Irrep ℂ n) x ↔
      (∀ i : Fin (n + 1), i ≠ 0 → v i = 0) ∧ (v 0 = 0 ∨ x () = n) := by
  change ((∀ _ : Unit, ⁅e ℂ, v⁆ = 0) ∧ ∀ i : Unit, ⁅h ℂ, v⁆ = (x i : ℂ) • v) ↔ _
  constructor
  · rintro ⟨h1, h2⟩
    have h3 : ∀ i : Fin (n + 1), i ≠ 0 → v i = 0 := by
      intro i hi
      have hpos : 0 < (i : ℕ) := Nat.pos_of_ne_zero fun h => hi (Fin.ext h)
      have hj : (i : ℕ) - 1 + 1 < n + 1 := by omega
      have h4 := congrFun (h1 ()) ⟨(i : ℕ) - 1, by omega⟩
      rw [Irrep.e_lie_apply, dif_pos hj] at h4
      have h5 : (⟨(i : ℕ) - 1 + 1, hj⟩ : Fin (n + 1)) = i := Fin.ext (by simp; omega)
      rw [h5] at h4
      have h6 : (n : ℂ) - (((i : ℕ) - 1 : ℕ) : ℂ) ≠ 0 := by
        rw [sub_ne_zero]
        norm_cast
        omega
      exact (mul_eq_zero.mp h4).resolve_left h6
    refine ⟨h3, ?_⟩
    have h4 := congrFun (h2 ()) 0
    rw [Irrep.h_lie_apply] at h4
    by_cases hv : v 0 = 0
    · exact Or.inl hv
    · refine Or.inr ?_
      have h5 : ((n : ℂ) - (x () : ℂ)) * v 0 = 0 := by
        rw [Irrep.smul_apply] at h4
        rw [sub_mul, ← h4]
        simp
      have h6 : (n : ℂ) = (x () : ℂ) := sub_eq_zero.mp ((mul_eq_zero.mp h5).resolve_right hv)
      exact_mod_cast h6.symm
  · rintro ⟨h1, h2⟩
    refine ⟨fun _ => ?_, fun _ => ?_⟩
    · funext i
      rw [Irrep.e_lie_apply]
      split_ifs with hi
      · rw [h1 ⟨(i : ℕ) + 1, hi⟩ (fun h => by simpa using congrArg Fin.val h), mul_zero]
        rfl
      · rfl
    · funext i
      rw [Irrep.h_lie_apply]
      rw [Irrep.smul_apply]
      by_cases hi : i = 0
      · subst hi
        rcases h2 with h2 | h2
        · rw [h2, mul_zero, mul_zero]
        · rw [h2]
          simp
      · rw [h1 i hi, mul_zero, mul_zero]

/-- The module `V(n)` of `sl₂` has no primitive vectors of a weight other than `n`. -/
theorem finrank_primitiveVectorSpace_irrep_of_ne {x : Unit → ℤ} (hx : x () ≠ n) :
    Module.finrank ℂ ((basis ℂ).primitiveVectorSpace (Irrep ℂ n) x) = 0 := by
  have h : (basis ℂ).primitiveVectorSpace (Irrep ℂ n) x = ⊥ := by
    rw [eq_bot_iff]
    intro v hv
    rw [mem_primitiveVectorSpace_irrep_iff] at hv
    rw [Submodule.mem_bot]
    funext i
    by_cases hi : i = 0
    · rw [hi]
      exact hv.2.resolve_right hx
    · exact hv.1 i hi
  rw [h, finrank_bot]

/-- The primitive vectors of weight `n` of the module `V(n)` of `sl₂` form a line. -/
theorem finrank_primitiveVectorSpace_irrep_self :
    Module.finrank ℂ ((basis ℂ).primitiveVectorSpace (Irrep ℂ n) fun _ => (n : ℤ)) = 1 := by
  have h : (basis ℂ).primitiveVectorSpace (Irrep ℂ n) (fun _ => (n : ℤ)) =
      Submodule.span ℂ {(Irrep.top : Irrep ℂ n)} := by
    ext v
    rw [mem_primitiveVectorSpace_irrep_iff, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨h1, -⟩
      refine ⟨v 0, ?_⟩
      funext i
      rw [Irrep.smul_apply, Irrep.top_apply]
      by_cases hi : i = 0
      · rw [if_pos hi, mul_one, hi]
      · rw [if_neg hi, mul_zero, h1 i hi]
    · rintro ⟨a, rfl⟩
      refine ⟨fun i hi => ?_, Or.inr rfl⟩
      rw [Irrep.smul_apply, Irrep.top_apply, if_neg hi, mul_zero]
  rw [h, finrank_span_singleton]
  intro h0
  have h1 := congrFun h0 0
  rw [Irrep.top_apply, if_pos rfl] at h1
  exact one_ne_zero h1

variable {k : Type*} [Field k] (q : kˣ) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- The deformation of the module `V(n)` of `sl₂` is the module `L_q(nϖ)` of quantum `sl₂`. -/
theorem nonempty_deformation_equiv_irrep :
    Nonempty (deformation (basis ℂ) (Irrep ℂ n) datum cartan_datum datum_d q hq
      ≃ₗ[Uq k q (RootDatum.rootLattice datum)]
        SimpleModule q (RootDatum.rootLattice datum) (datum.weight fun _ => (n : ℤ))) := by
  obtain ⟨e1⟩ := nonempty_deformation_equiv (basis ℂ) (Irrep ℂ n) datum cartan_datum datum_d q hq
    (fun _ => (n : ℤ))
    (fun x hx => finrank_primitiveVectorSpace_irrep_of_ne n fun h => hx (funext fun _ => h))
  exact ⟨e1.trans ((LinearEquiv.funCongrLeft _ _
    (finCongr (finrank_primitiveVectorSpace_irrep_self n).symm)).trans
      (LinearEquiv.funUnique (Fin 1) _ _))⟩

/-- For `q` not a root of unity the deformation of the module `V(n)` of `sl₂` has dimension
`n + 1`, the dimension of `V(n)`: it is the module `V_n` of quantum `sl₂`. -/
theorem finrank_deformation_irrep :
    Module.finrank k (deformation (basis ℂ) (Irrep ℂ n) datum cartan_datum datum_d q hq) =
      Module.finrank ℂ (Irrep ℂ n) := by
  obtain ⟨e1⟩ := nonempty_deformation_equiv_irrep n q hq
  rw [(e1.restrictScalars k).finrank_eq, Irrep.finrank_eq]
  refine VermaSanity.finrank_simpleModule q (RootDatum.rootLattice datum)
    (datum.weight fun _ => (n : ℤ)) hq n ?_
  rw [weight_datum]
  simp [RootDatum.rootLattice, CartanDatum.rankOne]

/-- The module `V(1)` is the defining module `ℂ²` of `sl₂`, and the two have isomorphic
deformations. -/
theorem nonempty_deformation_equiv_irrep_one :
    Nonempty (deformation (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq
      ≃ₗ[Uq k q (RootDatum.rootLattice datum)]
        deformation (basis ℂ) (Irrep ℂ 1) datum cartan_datum datum_d q hq) :=
  nonempty_deformation_equiv_of_lieModuleEquiv (basis ℂ) (Fin 2 → ℂ) datum cartan_datum datum_d q hq
    (Irrep.definingEquiv ℂ)

/-- Over the rational numbers at `q = 2` the deformation of the module `V(4)` of `sl₂` has
dimension five. -/
theorem finrank_deformation_irrep_rat :
    Module.finrank ℚ
      (deformation (basis ℂ) (Irrep ℂ 4) datum cartan_datum datum_d Sl2Weyl.unitTwo
        Sl2Weyl.unitTwo_pow_ne_one) = 5 := by
  rw [finrank_deformation_irrep 4 Sl2Weyl.unitTwo Sl2Weyl.unitTwo_pow_ne_one, Irrep.finrank_eq]

end Irrep

/-! ### Modules that are not of type 1 are not deformations -/

section Sign

variable {ι L : Type*} [Fintype ι] [DecidableEq ι] [LieRing L] [LieAlgebra ℂ L]
  [FiniteDimensional ℂ L] [LieAlgebra.IsSimple ℂ L] {H : LieSubalgebra ℂ L}
  (b : LieAlgebra.Basis ι H)
  (V : Type*) [AddCommGroup V] [Module ℂ V] [LieRingModule L V] [LieModule ℂ L V]
  [FiniteDimensional ℂ V]
  {k : Type*} [Field k] (C : CartanDatum ι) (hC : ∀ i j, C.cartan i j = b.A j i)
  (hd : ∃ i, C.d i = 1) (q : kˣ)
  (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)

/-- A module of the quantum group on which some `K μ` acts as `-1`, such as the module of
dimension one on which the `E i` and `F i` act as zero and the `K i` by signs, not all `1`, is
not the deformation of any module `V`, for `q` not a root of unity and `2 ≠ 0`: it is not of
type 1. -/
theorem not_nonempty_sign_equiv_deformation (h2 : (2 : k) ≠ 0)
    {s : (ι →₀ ℤ) →+ ℤ} {μ₀ : ι →₀ ℤ} (hs : Odd (s μ₀))
    (W : Type*) [AddCommGroup W] [Module k W] [Nontrivial W] :
    ¬ Nonempty (RepModule (Uq.scalarRep W (Uq.signHom q (RootDatum.rootLattice C) s))
      ≃ₗ[Uq k q (RootDatum.rootLattice C)] deformation b V C hC hd q hq) := by
  rintro ⟨e⟩
  have : Nontrivial (RepModule (Uq.scalarRep W (Uq.signHom q (RootDatum.rootLattice C) s))) :=
    inferInstanceAs (Nontrivial W)
  have : Nontrivial (deformation b V C hC hd q hq) := e.symm.toEquiv.nontrivial
  -- the deformation is of type 1 and nonzero: it has a nonzero weight vector
  have h1 := isTypeOne_deformation b V C hC hd q hq
  rw [isTypeOne_iff_iSup] at h1
  have hne : ∃ wt : (ι →₀ ℤ) →+ ℤ,
      weightSpace q (RootDatum.rootLattice C) (deformation b V C hC hd q hq) wt ≠ ⊥ := by
    by_contra hcon
    simp only [not_exists, not_not] at hcon
    simp only [hcon, iSup_bot] at h1
    exact bot_ne_top h1
  obtain ⟨wt, hwt⟩ := hne
  obtain ⟨m, hm, hm0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hwt
  have h3 := map_mem_weightSpace e.symm.toLinearMap hm
  rw [WeightModuleSanity.weightSpace_sign_eq_bot q (RootDatum.rootLattice C) W h2 hq hs wt,
    Submodule.mem_bot] at h3
  exact hm0 (e.symm.map_eq_zero_iff.mp h3)

end Sign

section SignSl2

open LieAlgebra Sl2Chevalley Sl2Braiding Sl2Weyl

/-- Quantum `sl₂` over the rational numbers at `q = 2`: the module of dimension one on which
`E` and `F` act as zero and `K` as `-1` is not the deformation of any module of `sl₂` of finite
dimension. -/
theorem not_nonempty_sign_equiv_deformation_rat (V : Type*) [AddCommGroup V] [Module ℂ V]
    [LieRingModule (SpecialLinear.sl (Fin 2) ℂ) V] [LieModule ℂ (SpecialLinear.sl (Fin 2) ℂ) V]
    [FiniteDimensional ℂ V] :
    ¬ Nonempty (RepModule (Uq.scalarRep ℚ (Uq.signHom unitTwo (RootDatum.rootLattice datum)
        (Finsupp.applyAddHom ())))
      ≃ₗ[Uq ℚ unitTwo (RootDatum.rootLattice datum)]
        deformation (basis ℂ) V datum cartan_datum datum_d unitTwo unitTwo_pow_ne_one) :=
  not_nonempty_sign_equiv_deformation (basis ℂ) V datum cartan_datum datum_d unitTwo
      unitTwo_pow_ne_one
    two_ne_zero (μ₀ := Finsupp.single () 1) (by simp) ℚ

/-- In that module `K` acts as `-1`. -/
theorem K_smul_sign_rat
    (m : RepModule (Uq.scalarRep ℚ (Uq.signHom unitTwo (RootDatum.rootLattice datum)
      (Finsupp.applyAddHom ())))) :
    Uq.K ℚ unitTwo (RootDatum.rootLattice datum) (Finsupp.single () 1) • m = -m := by
  obtain ⟨x, rfl⟩ := (RepModule.of (Uq.scalarRep ℚ (Uq.signHom unitTwo
    (RootDatum.rootLattice datum) (Finsupp.applyAddHom ())))).surjective m
  rw [RepModule.smul_of, Uq.scalarRep_apply, Uq.signHom_K, ← map_neg]
  simp

end SignSl2

end DeformationSanity

end QuantumGroup
