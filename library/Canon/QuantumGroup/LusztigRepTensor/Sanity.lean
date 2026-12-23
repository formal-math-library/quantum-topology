/-
Tests for the tensor product of the category `Rep_q(G)`.
-/
import Canon.QuantumGroup.LusztigRepTensor
import Canon.QuantumGroup.LusztigRepDual
import Canon.Lemmas.LinearAlgebra.ZigzagProjective
import Canon.Lemmas.QuantumGroup.LusztigRep.ClebschGordanSl2
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.LusztigRep.Sl3VectorBasis
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorCharacterSl2
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorHopf
import Canon.Lemmas.QuantumGroup.LusztigRep.TensorSl2
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Tests for `QuantumGroup.LusztigRep.tensorObj` and `QuantumGroup.LusztigRep.monoidalCategory`

* The action on pure tensors: `K_μ` acts as `K_μ ⊗ K_μ`, `E_i` as `E_i ⊗ K_i + 1 ⊗ E_i`, `F_i`
  as `F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`, the divided powers by the quantum binomial formulas, and an
  element of the integral form through any way of writing its coproduct.  The action is the
  tensor product of representations of a bialgebra, for the Hopf algebra structure of the
  restricted quantum group.
* The grading: degrees add, and the piece of degree `x` is the sum of the images of the
  `V_a ⊗ W_(x - a)`.
* The tensor product is functorial and associative, the trivial object is a unit on both sides,
  and the rank of a tensor product of free modules is the product of the ranks.
* The monoidal category: its unit object is `k` in degree `0` with the action through the
  counit, and its endomorphisms are the scalars; the forgetful functor to `k`-modules is
  faithful and monoidal with identities as structure isomorphisms, so that a morphism out of a
  tensor product is determined by its values on pure tensors; the values of the tensor product
  of morphisms and of the associativity and unit isomorphisms on pure tensors.
* Objects with a dual for this tensor product are finitely generated and projective over `k`;
  the torsion objects `ℚ[X] / (X)` over `ℚ[X]` and `ℤ / 2` over `ℤ` with the trivial action
  have no dual.  A finitely generated projective object `E` has the dual `E*` of
  `Canon.QuantumGroup.LusztigRepDual`, with evaluation `f ⊗ v ↦ f v`, and the morphisms
  `E* ⊗ M ⟶ N` correspond to the morphisms `M ⟶ E ⊗ N`.
* The tensor square of the vector representation `V(1)` of `SL₂`, over every commutative ring:
  the values of `E`, `F`, `E^(2)` and `K_μ` on the basis tensors, their degrees `2`, `0`, `-2`,
  the rank `4`, and the invariant vector `e₀ ⊗ e₁ - q⁻¹ • e₁ ⊗ e₀`.
* The same values of `E` in the tensor square of `V(1)` taken in the monoidal category, and the
  tensor product of `V(1)` with the module `k²` carrying the trivial action, in both orders:
  `E` acts through the factor `V(1)`.
* What fails: over `ℚ` at `q = 2` the flip of the two factors does not commute with `E`, so
  that it is no morphism of the monoidal category, and `E` does not act by the rule
  `E ⊗ 1 + 1 ⊗ E` of a Lie algebra; `e₀ ⊗ e₀` does not have degree `0`.
-/

namespace QuantumGroup

namespace LusztigRep

universe u

open CategoryTheory MonoidalCategory TensorProduct

noncomputable section

section General

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type u} [CommRing k] {q : kˣ}

/-! ### The action on pure tensors -/

/-- `K_μ` is group-like: it acts on a pure tensor as `K_μ ⊗ K_μ`. -/
theorem tensorObj_K_tmul (V W : LusztigRep G k q) (μ : Λ →+ ℤ) (v : V.V) (w : W.V) :
    (tensorObj V W).ρ (RestrictedUq.K G.latticeDatum k q μ) (v ⊗ₜ[k] w) =
      V.ρ (RestrictedUq.K G.latticeDatum k q μ) v ⊗ₜ[k]
        W.ρ (RestrictedUq.K G.latticeDatum k q μ) w := by
  change RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ _ = _
  rw [RestrictedUq.tensorRep_K, TensorProduct.map_tmul]

/-- `E_i` acts on a pure tensor through `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem tensorObj_E_tmul (V W : LusztigRep G k q) (i : I) (v : V.V) (w : W.V) :
    (tensorObj V W).ρ (RestrictedUq.E G.latticeDatum k q i 1) (v ⊗ₜ[k] w) =
      V.ρ (RestrictedUq.E G.latticeDatum k q i 1) v ⊗ₜ[k]
          W.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i)) w +
        v ⊗ₜ[k] W.ρ (RestrictedUq.E G.latticeDatum k q i 1) w := by
  change RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ _ = _
  rw [RestrictedUq.tensorRep_E, Finset.sum_range_succ, Finset.sum_range_one]
  simp [RestrictedUq.E_zero, add_comm]

/-- `F_i` acts on a pure tensor through `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem tensorObj_F_tmul (V W : LusztigRep G k q) (i : I) (v : V.V) (w : W.V) :
    (tensorObj V W).ρ (RestrictedUq.F G.latticeDatum k q i 1) (v ⊗ₜ[k] w) =
      V.ρ (RestrictedUq.F G.latticeDatum k q i 1) v ⊗ₜ[k] w +
        V.ρ (RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i)) v ⊗ₜ[k]
          W.ρ (RestrictedUq.F G.latticeDatum k q i 1) w := by
  change RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ _ = _
  rw [RestrictedUq.tensorRep_F, Finset.sum_range_succ, Finset.sum_range_one]
  simp [RestrictedUq.F_zero, add_comm]

/-- The divided power `E_i^(n)` acts on a pure tensor by the quantum binomial formula
`Δ E_i^(n) = ∑ s, q_i^(-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`. -/
theorem tensorObj_E_divided_tmul (V W : LusztigRep G k q) (i : I) (n : ℕ) (v : V.V) (w : W.V) :
    (tensorObj V W).ρ (RestrictedUq.E G.latticeDatum k q i n) (v ⊗ₜ[k] w) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ G.cartan.d i)⁻¹ : kˣ) : k) ^ (s * (n - s))) •
        (V.ρ (RestrictedUq.E G.latticeDatum k q i s) v ⊗ₜ[k]
          W.ρ (RestrictedUq.K G.latticeDatum k q (G.latticeDatum.root i) ^ s *
            RestrictedUq.E G.latticeDatum k q i (n - s)) w) := by
  change RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ _ = _
  rw [RestrictedUq.tensorRep_E, LinearMap.sum_apply]
  rfl

/-- The divided power `F_i^(n)` acts on a pure tensor by the quantum binomial formula
`Δ F_i^(n) = ∑ s, q_i^(s (n - s)) F_i^(s) K_i^(-(n - s)) ⊗ F_i^(n - s)`. -/
theorem tensorObj_F_divided_tmul (V W : LusztigRep G k q) (i : I) (n : ℕ) (v : V.V) (w : W.V) :
    (tensorObj V W).ρ (RestrictedUq.F G.latticeDatum k q i n) (v ⊗ₜ[k] w) =
      ∑ s ∈ Finset.range (n + 1), (((q ^ G.cartan.d i : kˣ) : k) ^ (s * (n - s))) •
        (V.ρ (RestrictedUq.F G.latticeDatum k q i s *
            RestrictedUq.K G.latticeDatum k q (-G.latticeDatum.root i) ^ (n - s)) v ⊗ₜ[k]
          W.ρ (RestrictedUq.F G.latticeDatum k q i (n - s)) w) := by
  change RestrictedUq.tensorRep G.isFiniteType V.ρ W.ρ _ _ = _
  rw [RestrictedUq.tensorRep_F, LinearMap.sum_apply]
  rfl

/-- The action of an element `x` of the integral form on a tensor product does not depend on
how its coproduct is written: it is `∑ i, ρ_V (u i) ⊗ ρ_W (v i)` for every way of writing the
coproduct of `x` in the quantum group over `ℚ(X)` as `∑ i, u i ⊗ v i` with `u i`, `v i` in the
integral form. -/
theorem tensorObj_ρ_ofLusztigForm (V W : LusztigRep G k q) {ι : Type*} (s : Finset ι)
    (u v : ι → Uq.lusztigForm ℤ ℚ G.latticeDatum) (x : Uq.lusztigForm ℤ ℚ G.latticeDatum)
    (h : Uq.comul (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum
        (x : Uq (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum) =
      ∑ i ∈ s, (u i : Uq (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum) ⊗ₜ[RatFunc ℚ]
        (v i : Uq (RatFunc ℚ) (genericParameter ℚ) G.latticeDatum)) :
    (tensorObj V W).ρ (RestrictedUq.ofLusztigForm G.latticeDatum k q x) =
      ∑ i ∈ s, TensorProduct.map (V.ρ (RestrictedUq.ofLusztigForm G.latticeDatum k q (u i)))
        (W.ρ (RestrictedUq.ofLusztigForm G.latticeDatum k q (v i))) :=
  RestrictedUq.tensorRep_ofLusztigForm G.isFiniteType V.ρ W.ρ s u v x h

/-- The action on a tensor product is the tensor product of representations of a bialgebra,
`ρ_(V ⊗ W) (a) = (ρ_V ⊗ ρ_W) (Δ a)`, for the Hopf algebra structure of the restricted quantum
group over `k`, the base change of that of the integral form. -/
theorem tensorObj_ρ_eq_tensorRep (V W : LusztigRep G k q) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType G.latticeDatum k q G.isFiniteType
    (tensorObj V W).ρ = Hopf.tensorRep V.ρ W.ρ :=
  RestrictedUq.tensorRep_eq_tensorRep_hopfAlgebraOfIsFiniteType G.isFiniteType V.ρ W.ρ

/-! ### The grading -/

/-- Degrees add: the tensor of a vector of degree `a` and a vector of degree `b` has degree
`a + b`. -/
theorem tmul_mem_tensorObj_weight (V W : LusztigRep G k q) {a b : Λ} {v : V.V} {w : W.V}
    (hv : v ∈ V.weight a) (hw : w ∈ W.weight b) :
    v ⊗ₜ[k] w ∈ (tensorObj V W).weight (a + b) :=
  Submodule.tmul_mem_tensorGrading hv hw

/-- The piece of degree `x` of a tensor product is the sum over `a` of the images of
`V_a ⊗ W_(x - a)`. -/
theorem tensorObj_weight_eq_iSup (V W : LusztigRep G k q) (x : Λ) :
    (tensorObj V W).weight x =
      ⨆ a, Submodule.map₂ (TensorProduct.mk k V.V W.V) (V.weight a) (W.weight (x - a)) := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (iSup_le fun a => Submodule.map₂_le.mpr ?_)
  · rintro _ ⟨a, b, rfl, v, hv, w, hw, rfl⟩
    refine Submodule.mem_iSup_of_mem a ?_
    rw [add_sub_cancel_left]
    exact Submodule.apply_mem_map₂ _ hv hw
  · intro v hv w hw
    have h := Submodule.tmul_mem_tensorGrading hv hw
    rwa [add_sub_cancel] at h

/-- The rank of a tensor product of free modules is the product of the ranks. -/
theorem finrank_tensorObj [Nontrivial k] (V W : LusztigRep G k q) [Module.Free k V.V]
    [Module.Free k W.V] :
    Module.finrank k (tensorObj V W).V = Module.finrank k V.V * Module.finrank k W.V :=
  Module.finrank_tensorProduct

/-! ### Functoriality, associativity and the unit -/

/-- The tensor product of two morphisms commutes with the action of the quantum group on the
tensor products. -/
theorem tensorObj_map_comp_ρ {V W V' W' : LusztigRep G k q} (f : V ⟶ V') (g : W ⟶ W')
    (a : RestrictedUq G.latticeDatum k q) :
    TensorProduct.map f.1 g.1 ∘ₗ (tensorObj V W).ρ a =
      (tensorObj V' W').ρ a ∘ₗ TensorProduct.map f.1 g.1 :=
  RestrictedUq.isRepHom_map_tensorRep G.isFiniteType f.2.1 g.2.1 a

/-- Coassociativity: the associativity isomorphism of the tensor product of modules intertwines
the actions of the quantum group on `(V ⊗ W) ⊗ X` and on `V ⊗ (W ⊗ X)`. -/
theorem tensorObj_assoc_comp_ρ (V W X : LusztigRep G k q)
    (a : RestrictedUq G.latticeDatum k q) :
    (TensorProduct.assoc k V.V W.V X.V).toLinearMap ∘ₗ (tensorObj (tensorObj V W) X).ρ a =
      (tensorObj V (tensorObj W X)).ρ a ∘ₗ (TensorProduct.assoc k V.V W.V X.V).toLinearMap :=
  RestrictedUq.isRepHom_assoc_tensorRep G.isFiniteType V.ρ W.ρ X.ρ a

/-- The trivial object is a left unit: the isomorphism `k ⊗ V ≃ V` intertwines the action of
the quantum group on the tensor product of the trivial object with `V` and its action on `V`. -/
theorem tensorObj_trivial_left (V : LusztigRep G k q) (a : RestrictedUq G.latticeDatum k q) :
    (TensorProduct.lid k V.V).toLinearMap ∘ₗ (tensorObj (trivial G k q) V).ρ a =
      V.ρ a ∘ₗ (TensorProduct.lid k V.V).toLinearMap :=
  RestrictedUq.isRepHom_lid_tensorRep G.isFiniteType V.ρ a

/-- The trivial object is a right unit: the isomorphism `V ⊗ k ≃ V` intertwines the action of
the quantum group on the tensor product of `V` with the trivial object and its action on `V`. -/
theorem tensorObj_trivial_right (V : LusztigRep G k q) (a : RestrictedUq G.latticeDatum k q) :
    (TensorProduct.rid k V.V).toLinearMap ∘ₗ (tensorObj V (trivial G k q)).ρ a =
      V.ρ a ∘ₗ (TensorProduct.rid k V.V).toLinearMap :=
  RestrictedUq.isRepHom_rid_tensorRep G.isFiniteType V.ρ a

/-- The isomorphism `k ⊗ V ≃ V` carries the piece of degree `x` of the tensor product of the
trivial object with `V` onto the piece of degree `x` of `V`. -/
theorem map_lid_tensorObj_trivial_weight (V : LusztigRep G k q) (x : Λ) :
    ((tensorObj (trivial G k q) V).weight x).map (TensorProduct.lid k V.V).toLinearMap =
      V.weight x := by
  refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun t ht => ?_) fun v hv => ?_
  · exact Submodule.lid_mem_of_mem_tensorGrading (fun _ ha => singleDegree_of_ne k k ha) ht
  · exact ⟨(TensorProduct.lid k V.V).symm v,
      Submodule.lid_symm_mem_tensorGrading (singleDegree_self k k 0) hv,
      (TensorProduct.lid k V.V).apply_symm_apply v⟩

/-! ### The trivial object -/

/-- On the trivial object `K_μ` acts as the identity. -/
theorem trivial_ρ_K (μ : Λ →+ ℤ) (c : k) :
    (trivial G k q).ρ (RestrictedUq.K G.latticeDatum k q μ) c = c := by
  change RestrictedUq.trivialRep G.latticeDatum k q _ c = c
  rw [RestrictedUq.trivialRep_K, Module.End.one_apply]

/-- On the trivial object the divided powers `E_i^(r)` with `r ≠ 0` act by zero. -/
theorem trivial_ρ_E (i : I) {r : ℕ} (hr : r ≠ 0) (c : k) :
    (trivial G k q).ρ (RestrictedUq.E G.latticeDatum k q i r) c = 0 := by
  change RestrictedUq.trivialRep G.latticeDatum k q _ c = 0
  rw [RestrictedUq.trivialRep_E, if_neg hr, LinearMap.zero_apply]

/-- On the trivial object the divided powers `F_i^(r)` with `r ≠ 0` act by zero. -/
theorem trivial_ρ_F (i : I) {r : ℕ} (hr : r ≠ 0) (c : k) :
    (trivial G k q).ρ (RestrictedUq.F G.latticeDatum k q i r) c = 0 := by
  change RestrictedUq.trivialRep G.latticeDatum k q _ c = 0
  rw [RestrictedUq.trivialRep_F, if_neg hr, LinearMap.zero_apply]

/-- The trivial object lies in degree `0`. -/
theorem trivial_weight_zero : (trivial G k q).weight 0 = ⊤ :=
  singleDegree_self k k 0

/-- The pieces of nonzero degree of the trivial object are zero. -/
theorem trivial_weight_of_ne {x : Λ} (hx : x ≠ 0) : (trivial G k q).weight x = ⊥ :=
  singleDegree_of_ne k k hx

/-- The trivial object is the object of the character of the weight `0` on the module `k`: the
two actions of the quantum group on `k` agree. -/
theorem trivial_ρ_eq_ofCharacter :
    (trivial G k q).ρ = (ofCharacter G k q (x := 0) (fun i => map_zero (G.coroot i)) k).ρ := by
  refine RestrictedUq.algHom_ext G.latticeDatum k q (fun i n => ?_) (fun i n => ?_) fun μ => ?_
  · change RestrictedUq.trivialRep G.latticeDatum k q _ =
      RestrictedUq.weightRep G.latticeDatum k q (AddMonoidHom.eval 0) _ k _
    refine LinearMap.ext fun c => ?_
    by_cases hn : n = 0
    · rw [hn, RestrictedUq.E_zero, map_one, map_one]
    · rw [RestrictedUq.trivialRep_E, if_neg hn, RestrictedUq.weightRep_E _ _ _ _ _ _ i hn,
        LinearMap.zero_apply]
  · change RestrictedUq.trivialRep G.latticeDatum k q _ =
      RestrictedUq.weightRep G.latticeDatum k q (AddMonoidHom.eval 0) _ k _
    refine LinearMap.ext fun c => ?_
    by_cases hn : n = 0
    · rw [hn, RestrictedUq.F_zero, map_one, map_one]
    · rw [RestrictedUq.trivialRep_F, if_neg hn, RestrictedUq.weightRep_F _ _ _ _ _ _ i hn,
        LinearMap.zero_apply]
  · change RestrictedUq.trivialRep G.latticeDatum k q _ =
      RestrictedUq.weightRep G.latticeDatum k q (AddMonoidHom.eval 0) _ k _
    refine LinearMap.ext fun c => ?_
    rw [RestrictedUq.trivialRep_K, RestrictedUq.weightRep_K, Module.End.one_apply,
      AddMonoidHom.eval_apply_apply, map_zero, zpow_zero, Units.val_one, one_smul]

/-! ### The monoidal category -/

/-- The unit object of the monoidal category `Rep_q(G)` is the module `k` on which the quantum
group acts through its counit: `K_μ` acts as the identity and the divided powers `E_i^(r)` and
`F_i^(r)` with `r ≠ 0` act by zero. -/
theorem monoidalCategory_tensorUnit_ρ (μ : Λ →+ ℤ) (i : I) {r : ℕ} (hr : r ≠ 0) (c : k) :
    (monoidalCategory.tensorUnit : LusztigRep G k q).ρ (RestrictedUq.K G.latticeDatum k q μ) c =
        c ∧
      (monoidalCategory.tensorUnit : LusztigRep G k q).ρ
        (RestrictedUq.E G.latticeDatum k q i r) c = 0 ∧
      (monoidalCategory.tensorUnit : LusztigRep G k q).ρ
        (RestrictedUq.F G.latticeDatum k q i r) c = 0 :=
  ⟨trivial_ρ_K μ c, trivial_ρ_E i hr c, trivial_ρ_F i hr c⟩

/-- The unit object of the monoidal category `Rep_q(G)` lies in degree `0`: its pieces of
nonzero degree are zero. -/
theorem monoidalCategory_tensorUnit_weight {x : Λ} (hx : x ≠ 0) :
    (monoidalCategory.tensorUnit : LusztigRep G k q).weight 0 = ⊤ ∧
      (monoidalCategory.tensorUnit : LusztigRep G k q).weight x = ⊥ :=
  ⟨trivial_weight_zero, trivial_weight_of_ne hx⟩

/-- The endomorphisms of the unit object of the monoidal category `Rep_q(G)` are the scalars:
every endomorphism is a multiple of the identity. -/
theorem monoidalCategory_tensorUnit_end
    (f : (monoidalCategory.tensorUnit : LusztigRep G k q) ⟶ monoidalCategory.tensorUnit) :
    ∃ c : k, f = c • 𝟙 (monoidalCategory.tensorUnit : LusztigRep G k q) := by
  have h : ∀ (g : k →ₗ[k] k) (c : k), g c = g 1 * c := fun g c => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  exact ⟨f.1 (1 : k), hom_ext (LinearMap.ext fun c => h f.1 c)⟩

/-- The forgetful functor from the monoidal category `Rep_q(G)` to `k`-modules is monoidal with
identities as structure isomorphisms: the underlying module of a tensor
product is the tensor product of the underlying modules, that of the unit object is `k`, and
the associativity and unit isomorphisms are those of modules. -/
theorem monoidalCategory_exists_monoidal_forget :
    ∃ m : @Functor.Monoidal _ _ monoidalCategory _ _ _ (forget (G := G) (k := k) (q := q)),
      (∀ V W : LusztigRep G k q,
        @Functor.LaxMonoidal.μ _ _ monoidalCategory _ _ _ forget m.toLaxMonoidal V W =
          𝟙 ((forget (G := G) (k := k) (q := q)).obj (tensorObj V W))) ∧
      @Functor.LaxMonoidal.ε _ _ monoidalCategory _ _ _ (forget (G := G) (k := k) (q := q))
        m.toLaxMonoidal = 𝟙 (ModuleCat.of k k) := by
  refine ⟨Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f Z =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      μIso_hom_natural_right := fun Z f =>
        ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      associativity := fun X Y Z =>
        ModuleCat.hom_ext (TensorProduct.ext_threefold fun _ _ _ => rfl)
      left_unitality := fun X => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl)
      right_unitality := fun X => ModuleCat.hom_ext (TensorProduct.ext' fun _ _ => rfl) },
    fun V W => rfl, rfl⟩

/-- The forgetful functor from the monoidal category `Rep_q(G)` to `k`-modules is faithful and
monoidal. -/
theorem monoidalCategory_faithful_monoidal_forget :
    (forget (G := G) (k := k) (q := q)).Faithful ∧
      Nonempty (@Functor.Monoidal _ _ monoidalCategory _ _ _
        (forget (G := G) (k := k) (q := q))) :=
  ⟨inferInstance, monoidalCategory_exists_monoidal_forget.elim fun m _ => ⟨m⟩⟩

/-- Two morphisms of the monoidal category `Rep_q(G)` out of a tensor product that agree on the
pure tensors are equal. -/
theorem monoidalCategory_hom_ext_tmul {V W X : LusztigRep G k q}
    {f g : monoidalCategory.tensorObj V W ⟶ X}
    (h : ∀ (v : V.V) (w : W.V), f.1 (v ⊗ₜ[k] w) = g.1 (v ⊗ₜ[k] w)) : f = g :=
  hom_ext (TensorProduct.ext' h)

/-! ### Objects with a dual -/

/-- An object `X` with a dual `Y` for this tensor product is finitely generated and projective
over `k`: if `η : 1 ⟶ X ⊗ Y` and `ε : Y ⊗ X ⟶ 1` are morphisms from and to the trivial object
with `(X ⊗ ε) ∘ (η ⊗ X) = id` on the vectors of `X`, then writing `η 1 = ∑ aⱼ ⊗ bⱼ` every
vector is `x = ∑ ε (bⱼ ⊗ x) aⱼ`. -/
theorem finite_projective_of_tensorObj_zigzag (X Y : LusztigRep G k q)
    (η : trivial G k q ⟶ tensorObj X Y) (ε : tensorObj Y X ⟶ trivial G k q)
    (h : ∀ x : X.V, TensorProduct.rid k X.V (LinearMap.lTensor X.V ε.1
      (TensorProduct.assoc k X.V Y.V X.V (η.1 (1 : k) ⊗ₜ[k] x))) = x) :
    Module.Finite k X.V ∧ Module.Projective k X.V :=
  ⟨Module.finite_of_zigzag (N := Y.V) η.1 ε.1 h,
    Module.projective_of_zigzag (N := Y.V) η.1 ε.1 h⟩

/-- An object of the monoidal category `Rep_q(G)` that has a right dual is finitely generated
and projective over `k`. -/
theorem finite_projective_of_exactPairing (X Y : LusztigRep G k q)
    [@ExactPairing _ _ monoidalCategory X Y] :
    Module.Finite k X.V ∧ Module.Projective k X.V := by
  refine finite_projective_of_tensorObj_zigzag X Y (η_ X Y) (ε_ X Y) fun x => ?_
  have hz := congrArg (fun f : 𝟙_ (LusztigRep G k q) ⊗ X ⟶ X ⊗ 𝟙_ (LusztigRep G k q) =>
    TensorProduct.rid k X.V (f.1 ((1 : k) ⊗ₜ[k] x)))
    (ExactPairing.evaluation_coevaluation' (X := X) (Y := Y))
  refine Eq.trans ?_ (hz.trans ?_)
  · rfl
  · change TensorProduct.rid k X.V ((TensorProduct.rid k X.V).symm
      (TensorProduct.lid k X.V ((1 : k) ⊗ₜ[k] x))) = x
    rw [LinearEquiv.apply_symm_apply, TensorProduct.lid_tmul, one_smul]

/-- The object `ℚ[X] / (X)` of `Rep_q(G)` over `ℚ[X]`, in degree `0` and with the trivial
action. -/
abbrev torsionObj (G : ReductiveDatum I Λ) (q : (Polynomial ℚ)ˣ) :
    LusztigRep G (Polynomial ℚ) q :=
  ofCharacter G (Polynomial ℚ) q (x := 0) (fun i => map_zero (G.coroot i))
    (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})

/-- Over `ℚ[X]` the object `ℚ[X] / (X)` of degree `0` with the trivial action, which is
finitely generated and not projective, has no dual for this tensor product: no morphisms
`η : 1 ⟶ ℚ[X] / (X) ⊗ Y` and `ε : Y ⊗ ℚ[X] / (X) ⟶ 1` satisfy the zigzag identity, whatever
`Y` is. -/
theorem not_zigzag_tensorObj_torsionObj (G : ReductiveDatum I Λ) (q : (Polynomial ℚ)ˣ)
    (Y : LusztigRep G (Polynomial ℚ) q)
    (η : trivial G (Polynomial ℚ) q ⟶ tensorObj (torsionObj G q) Y)
    (ε : tensorObj Y (torsionObj G q) ⟶ trivial G (Polynomial ℚ) q) :
    ¬ ∀ x : (torsionObj G q).V, TensorProduct.rid (Polynomial ℚ) (torsionObj G q).V
      (LinearMap.lTensor (torsionObj G q).V ε.1
        (TensorProduct.assoc (Polynomial ℚ) (torsionObj G q).V Y.V (torsionObj G q).V
          (η.1 (1 : Polynomial ℚ) ⊗ₜ[Polynomial ℚ] x))) = x := by
  intro h
  have hp : Module.Projective (Polynomial ℚ)
      (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)}) :=
    (finite_projective_of_tensorObj_zigzag (torsionObj G q) Y η ε h).2
  have h2 : IsSMulRegular (Polynomial ℚ ⧸ Ideal.span {(Polynomial.X : Polynomial ℚ)})
      (Polynomial.X : Polynomial ℚ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero Polynomial.X_ne_zero)
  have h3 : (Polynomial.X : Polynomial ℚ) •
      (Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ)}) 1) =
      (Polynomial.X : Polynomial ℚ) • 0 := by
    rw [smul_zero]
    change Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℚ)})
      ((Polynomial.X : Polynomial ℚ) * 1) = 0
    rw [mul_one, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  have h4 : (1 : Polynomial ℚ) ∈ Ideal.span {(Polynomial.X : Polynomial ℚ)} :=
    Ideal.Quotient.eq_zero_iff_mem.mp (h2 h3)
  exact Polynomial.not_isUnit_X
    (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one _).mpr h4))

/-- Over `ℤ` the object `ℤ / 2` of degree `0` with the trivial action has no right dual in the
monoidal category `Rep_q(G)`. -/
theorem isEmpty_exactPairing_ofCharacter_zmod_two (G : ReductiveDatum I Λ) (q : ℤˣ)
    (Y : LusztigRep G ℤ q) :
    IsEmpty (@ExactPairing _ _ monoidalCategory
      (ofCharacter G ℤ q (x := 0) (fun i => map_zero (G.coroot i)) (ZMod 2)) Y) := by
  refine ⟨fun h => ?_⟩
  have : Module.Projective ℤ (ZMod 2) :=
    (@finite_projective_of_exactPairing _ _ _ _ _ _ G ℤ _ q
      (ofCharacter G ℤ q (x := 0) (fun i => map_zero (G.coroot i)) (ZMod 2)) Y h).2
  have h2 : IsSMulRegular (ZMod 2) (2 : ℤ) :=
    Module.Flat.isSMulRegular_of_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero (by norm_num))
  have h3 : (1 : ZMod 2) = 0 := h2 (by decide)
  exact one_ne_zero h3

/-- A finitely generated projective object `E` of the monoidal category `Rep_q(G)` has the
right dual `E*`, the dual module with the contragredient action: there is an exact pairing of
`E` and `E*` whose evaluation `E* ⊗ E ⟶ 1` is `f ⊗ v ↦ f v`. -/
theorem monoidalCategory_exists_exactPairing_dual (E : LusztigRep G k q) [Module.Finite k E.V]
    [Module.Projective k E.V] :
    ∃ p : @ExactPairing _ _ monoidalCategory E E.dual,
      ∀ (f : Module.Dual k E.V) (v : E.V), p.evaluation'.1 (f ⊗ₜ[k] v) = f v :=
  ⟨{ coevaluation' := E.coevaluation
     evaluation' := E.evaluation
     coevaluation_evaluation' :=
       hom_ext (Module.contractLeft_assoc_projectiveCoevaluation k E.V)
     evaluation_coevaluation' :=
       hom_ext (Module.contractLeft_assoc_projectiveCoevaluation' k E.V) },
    fun _ _ => rfl⟩

/-- Tensoring with a finitely generated projective object `E` of the monoidal category
`Rep_q(G)` is right adjoint to tensoring with its dual `E*`: the morphisms `E* ⊗ M ⟶ N`
correspond to the morphisms `M ⟶ E ⊗ N`. -/
theorem monoidalCategory_nonempty_hom_dual_tensor_equiv (E M N : LusztigRep G k q)
    [Module.Finite k E.V] [Module.Projective k E.V] :
    Nonempty ((monoidalCategory.tensorObj E.dual M ⟶ N) ≃
      (M ⟶ monoidalCategory.tensorObj E N)) := by
  obtain ⟨p, -⟩ := monoidalCategory_exists_exactPairing_dual E
  exact ⟨tensorLeftHomEquiv M E E.dual N⟩

/-! ### Plumbing: the monoidal structure is made of `tensorObj` and the trivial object -/

/-- In the monoidal category `Rep_q(G)` the tensor product of two objects is `tensorObj` and
the unit object is the trivial object. -/
theorem monoidalCategory_tensorObj (V W : LusztigRep G k q) :
    monoidalCategory.tensorObj V W = tensorObj V W ∧
      (monoidalCategory.tensorUnit : LusztigRep G k q) = trivial G k q :=
  ⟨rfl, rfl⟩

/-- In the monoidal category `Rep_q(G)` the tensor product of two morphisms is the tensor
product of the linear maps: `v ⊗ w ↦ f v ⊗ g w`. -/
theorem monoidalCategory_tensorHom_tmul {V W V' W' : LusztigRep G k q} (f : V ⟶ V')
    (g : W ⟶ W') (v : V.V) (w : W.V) :
    (monoidalCategory.tensorHom f g).1 (v ⊗ₜ[k] w) = f.1 v ⊗ₜ[k] g.1 w :=
  rfl

/-- In the monoidal category `Rep_q(G)` the associativity isomorphism is
`(v ⊗ w) ⊗ x ↦ v ⊗ (w ⊗ x)`. -/
theorem monoidalCategory_associator_hom_tmul (V W X : LusztigRep G k q) (v : V.V) (w : W.V)
    (x : X.V) :
    (monoidalCategory.associator V W X).hom.1 ((v ⊗ₜ[k] w) ⊗ₜ[k] x) = v ⊗ₜ[k] (w ⊗ₜ[k] x) :=
  rfl

/-- In the monoidal category `Rep_q(G)` the left unit isomorphism is `c ⊗ v ↦ c • v`. -/
theorem monoidalCategory_leftUnitor_hom_tmul (V : LusztigRep G k q) (c : k) (v : V.V) :
    (monoidalCategory.leftUnitor V).hom.1 (c ⊗ₜ[k] v) = c • v :=
  rfl

/-- In the monoidal category `Rep_q(G)` the right unit isomorphism is `v ⊗ c ↦ c • v`. -/
theorem monoidalCategory_rightUnitor_hom_tmul (V : LusztigRep G k q) (c : k) (v : V.V) :
    (monoidalCategory.rightUnitor V).hom.1 (v ⊗ₜ[k] c) = c • v :=
  rfl

/-- The tensor product of two objects of `Rep_q^fd(G)` is the tensor product of the underlying
objects of `Rep_q(G)`, and the unit of `Rep_q^fd(G)` is the trivial object. -/
theorem fd_tensor_obj (X Y : FreeLusztigRep G k q) :
    (X ⊗ Y).obj = tensorObj X.obj Y.obj ∧ (𝟙_ (FreeLusztigRep G k q)).obj = trivial G k q :=
  ⟨rfl, rfl⟩

end General

section SL2

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k] (q : kˣ)

/-! ### The tensor square of the vector representation of `SL₂`

The Weyl module `V(1) = weyl sl2 k q 1 1 rfl` is `k²` with basis `e₀` of degree `1` and `e₁` of
degree `-1`, where `E e₁ = e₀` and `F e₀ = e₁`. -/

/-- In the tensor square of `V(1)`, `E (e₁ ⊗ e₀) = q • e₀ ⊗ e₀`: the factor `q` comes from
`K` acting on the second factor, as `Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem tensorObj_sl2Vect_E_down_up :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (q : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_E_down_up k q

/-- In the tensor square of `V(1)`, `E (e₀ ⊗ e₁) = e₀ ⊗ e₀`, without a factor. -/
theorem tensorObj_sl2Vect_E_up_down :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_E_up_down k q

/-- In the tensor square of `V(1)`, `E (e₁ ⊗ e₁) = q⁻¹ • e₀ ⊗ e₁ + e₁ ⊗ e₀`: here `K` acts
on the second factor `e₁` by `q⁻¹`. -/
theorem tensorObj_sl2Vect_E_down_down :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 +
        Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_E_down_down k q

/-- In the tensor square of `V(1)` the vector `e₀ ⊗ e₀` is a highest weight vector and
`e₁ ⊗ e₁` a lowest weight vector: `E (e₀ ⊗ e₀) = 0` and `F (e₁ ⊗ e₁) = 0`. -/
theorem tensorObj_sl2Vect_E_up_up_F_down_down :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 ∧
      (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (F sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 :=
  ⟨tensorRep_sl2Vect_E_up_up k q, tensorRep_sl2Vect_F_down_down k q⟩

/-- In the tensor square of `V(1)`, `F (e₀ ⊗ e₀) = e₁ ⊗ e₀ + q⁻¹ • e₀ ⊗ e₁`, as
`Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem tensorObj_sl2Vect_F_up_up :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (F sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 +
        ((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_F_up_up k q

/-- In the tensor square of `V(1)`, `F (e₁ ⊗ e₀) = q • e₁ ⊗ e₁`. -/
theorem tensorObj_sl2Vect_F_down_up :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (F sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (q : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_F_down_up k q

/-- In the tensor square of `V(1)`, `F (e₀ ⊗ e₁) = e₁ ⊗ e₁`, without a factor. -/
theorem tensorObj_sl2Vect_F_up_down :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (F sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_F_up_down k q

/-- In the tensor square of `V(1)`, the divided power `E^(2)` sends `e₁ ⊗ e₁` to `e₀ ⊗ e₀`,
over every commutative ring and for every `q`, also when `q + q⁻¹ = 0`. -/
theorem tensorObj_sl2Vect_E_two_down_down :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 2)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_E_two_down_down k q

/-- In the tensor square of `V(1)` every `K_μ` fixes `e₀ ⊗ e₁`. -/
theorem tensorObj_sl2Vect_K_up_down (μ : ℤ →+ ℤ) :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (K sl2.latticeDatum k q μ)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_K_up_down k q μ

/-- In the tensor square of `V(1)`, `K_μ (e₀ ⊗ e₀) = q ^ ⟨2, μ⟩ • e₀ ⊗ e₀`. -/
theorem tensorObj_sl2Vect_K_up_up (μ : ℤ →+ ℤ) :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (K sl2.latticeDatum k q μ)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      ((q ^ μ 2 : kˣ) : k) •
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  tensorRep_sl2Vect_K_up_up k q μ

/-- The degrees of the basis tensors of the tensor square of `V(1)`: `e₀ ⊗ e₀` has degree `2`,
`e₀ ⊗ e₁` and `e₁ ⊗ e₀` have degree `0`, and `e₁ ⊗ e₁` has degree `-2`. -/
theorem tensorObj_sl2Vect_mem_weight :
    (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).weight 2 ∧
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).weight 0 ∧
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).weight 0 ∧
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∈
        (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).weight (-2) := by
  have h0 : (Pi.single 0 1 : Fin 2 → k) ∈ (weyl sl2 k q 1 1 rfl).weight 1 :=
    sl2.single_mem_weylDegree k 1 1 (0 : Fin 2) (1 : k)
  have h1 : (Pi.single 1 1 : Fin 2 → k) ∈ (weyl sl2 k q 1 1 rfl).weight (-1) :=
    sl2.single_mem_weylDegree k 1 1 (1 : Fin 2) (1 : k)
  have h00 := tmul_mem_tensorObj_weight _ _ h0 h0
  have h01 := tmul_mem_tensorObj_weight _ _ h0 h1
  have h10 := tmul_mem_tensorObj_weight _ _ h1 h0
  have h11 := tmul_mem_tensorObj_weight _ _ h1 h1
  rw [show (1 : ℤ) + 1 = 2 by norm_num] at h00
  rw [show (1 : ℤ) + -1 = 0 by norm_num] at h01
  rw [show (-1 : ℤ) + 1 = 0 by norm_num] at h10
  rw [show (-1 : ℤ) + -1 = -2 by norm_num] at h11
  exact ⟨h00, h01, h10, h11⟩

/-- The tensor square of `V(1)` has rank `4`. -/
theorem finrank_tensorObj_sl2Vect [Nontrivial k] :
    Module.finrank k (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).V = 4 := by
  change Module.finrank k ((Fin 2 → k) ⊗[k] (Fin 2 → k)) = 4
  rw [Module.finrank_tensorProduct, Module.finrank_fin_fun]

/-- The vector `e₀ ⊗ e₁ - q⁻¹ • e₁ ⊗ e₀` of the tensor square of `V(1)` is invariant: `E` and
`F` kill it. -/
theorem tensorObj_sl2Vect_invariant :
    (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 -
          ((q⁻¹ : kˣ) : k) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
        0 ∧
      (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ (F sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 -
          ((q⁻¹ : kˣ) : k) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
        0 := by
  have hx : ∀ x : (Fin 2 → k) ⊗[k] (Fin 2 → k), x - ((q⁻¹ : kˣ) : k) • (q : k) • x = 0 :=
    fun x => by rw [smul_smul, Units.inv_mul, one_smul, sub_self]
  constructor
  · refine (map_sub _ _ _).trans ?_
    refine (congrArg₂ _ (tensorObj_sl2Vect_E_up_down k q)
      ((map_smul _ _ _).trans (congrArg _ (tensorObj_sl2Vect_E_down_up k q)))).trans ?_
    exact hx _
  · refine (map_sub _ _ _).trans ?_
    refine (congrArg₂ _ (tensorObj_sl2Vect_F_up_down k q)
      ((map_smul _ _ _).trans (congrArg _ (tensorObj_sl2Vect_F_down_up k q)))).trans ?_
    exact hx _

/-! ### The tensor square of `V(1)` in the monoidal category -/

/-- In the tensor square of `V(1)` in the monoidal category `Rep_q(SL₂)` the generator `E` acts
through `Δ E = E ⊗ K + 1 ⊗ E`, with `K` on the second factor: `E (e₁ ⊗ e₀) = q • e₀ ⊗ e₀`
and `E (e₀ ⊗ e₁) = e₀ ⊗ e₀`. -/
theorem monoidalCategory_tensorObj_sl2Vect_E :
    (monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (q : k) • (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∧
    (monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  ⟨tensorRep_sl2Vect_E_down_up k q, tensorRep_sl2Vect_E_up_down k q⟩

/-! ### The vector representation tensored with a trivial action -/

/-- The quantum group acts on the tensor product of the vector representation `V(1)` of `SL₂`
with the module `k²` of degree `0` carrying the trivial action through `V(1)`: in
`V(1) ⊗ k²` it acts on the first factor, `E (e₁ ⊗ e₁) = e₀ ⊗ e₁`, and in `k² ⊗ V(1)` on the
second factor, `E (e₁ ⊗ e₁) = e₁ ⊗ e₀`. -/
theorem monoidalCategory_sl2Vect_tensor_ofCharacter_E :
    (monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl)
        (ofCharacter sl2 k q (x := 0) (fun i => map_zero (sl2.coroot i)) (Fin 2 → k))).ρ
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∧
    (monoidalCategory.tensorObj
        (ofCharacter sl2 k q (x := 0) (fun i => map_zero (sl2.coroot i)) (Fin 2 → k))
        (weyl sl2 k q 1 1 rfl)).ρ (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) :=
  ⟨tensorRep_sl2Vect_character_E_down_down k q, tensorRep_character_sl2Vect_E_down_down k q⟩

/-! ### The decomposition of the tensor square of `V(1)` -/

/-- **Clebsch–Gordan for `V(1) ⊗ V(1)`**: when `q + q⁻¹` is a unit of `k`, the tensor square of
the vector representation in the monoidal category `Rep_q(SL₂)` is the direct sum of the Weyl
module `V(2)` and of the unit object.  There are morphisms `i₂ : V(2) ⟶ V(1) ⊗ V(1)` and
`i₀ : 𝟙 ⟶ V(1) ⊗ V(1)` with retractions `p₂`, `p₀` such that `p₂ ≫ i₂ + p₀ ≫ i₀` is the
identity of `V(1) ⊗ V(1)`; `i₂` sends the highest weight vector `f₀` of `V(2)` to `e₀ ⊗ e₀`,
and `i₀` sends `1` to the invariant vector `e₀ ⊗ e₁ - q⁻¹ e₁ ⊗ e₀`. -/
theorem monoidalCategory_sl2Vect_tensor_sl2Vect_biproduct
    (h : IsUnit ((q : k) + ((q⁻¹ : kˣ) : k))) :
    ∃ (i₂ : weyl sl2 k q 2 2 rfl ⟶
        monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl))
      (p₂ : monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl) ⟶
        weyl sl2 k q 2 2 rfl)
      (i₀ : (monoidalCategory.tensorUnit : LusztigRep sl2 k q) ⟶
        monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl))
      (p₀ : monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl) ⟶
        (monoidalCategory.tensorUnit : LusztigRep sl2 k q)),
      i₂ ≫ p₂ = 𝟙 _ ∧ i₀ ≫ p₀ = 𝟙 _ ∧ p₂ ≫ i₂ + p₀ ≫ i₀ = 𝟙 _ ∧
        i₂.1 (Pi.single 0 1 : Fin 3 → k) =
          (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∧
        i₀.1 (1 : k) = (Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 -
          ((q⁻¹ : kˣ) : k) • Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 :
            (Fin 2 → k) ⊗[k] (Fin 2 → k)) := by
  obtain ⟨u, hu⟩ := h.exists_left_inv
  have hI := cgIncl_comp_ρ k q
  have hU := cgUnit_comp_ρ k q
  exact ⟨⟨cgIncl k q, hI, cgIncl_mem_weight k q⟩,
    ⟨cgProj k q u, comp_eq_comp_of_retraction hI hU (cgProj_comp_cgIncl hu)
      (cgProj_comp_cgUnit u) (cgIncl_comp_cgProj_add hu), cgProj_mem_weight k q u⟩,
    ⟨cgUnit k q, hU, cgUnit_mem_weight k q⟩,
    ⟨cgCounit k q u, comp_eq_comp_of_retraction hU hI (cgCounit_comp_cgUnit hu)
      (cgCounit_comp_cgIncl u) ((add_comm _ _).trans (cgIncl_comp_cgProj_add hu)),
      cgCounit_mem_weight k q u⟩,
    hom_ext (cgProj_comp_cgIncl hu), hom_ext (cgCounit_comp_cgUnit hu),
    hom_ext (cgIncl_comp_cgProj_add hu), cgIncl_single_zero k q, cgUnit_one k q⟩

/-! ### What fails -/

/-- Over a nontrivial ring in which `q + q⁻¹ = 0` the unit object of the monoidal category
`Rep_q(SL₂)` is not a direct summand of the tensor square of `V(1)`: the invariant vectors are
the multiples of `F (e₀ ⊗ e₀)`, which every morphism to the unit object kills.  (At such `q`
the tensor square is not the sum of `V(2)` and the unit object.) -/
theorem monoidalCategory_not_exists_hom_tensorUnit_retract [Nontrivial k]
    (hq : (q : k) + ((q⁻¹ : kˣ) : k) = 0) :
    ¬ ∃ (i₀ : (monoidalCategory.tensorUnit : LusztigRep sl2 k q) ⟶
        monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl))
      (p₀ : monoidalCategory.tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl) ⟶
        (monoidalCategory.tensorUnit : LusztigRep sl2 k q)),
      i₀ ≫ p₀ = 𝟙 _ := by
  rintro ⟨i₀, p₀, h⟩
  have h1 : p₀.1 (i₀.1 (1 : k)) = (1 : k) := congrArg (fun f => f.1 (1 : k)) h
  have hE : tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (E sl2.latticeDatum k q 0 1) (i₀.1 (1 : k)) = 0 := by
    have h2 := LinearMap.congr_fun (i₀.2.1 (E sl2.latticeDatum k q 0 1)) (1 : k)
    refine (show _ = i₀.1 (trivialRep sl2.latticeDatum k q (E sl2.latticeDatum k q 0 1) (1 : k))
      from h2.symm).trans ?_
    rw [trivialRep_E, if_neg one_ne_zero]
    exact map_zero i₀.1
  have hF : tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (F sl2.latticeDatum k q 0 1) (i₀.1 (1 : k)) = 0 := by
    have h2 := LinearMap.congr_fun (i₀.2.1 (F sl2.latticeDatum k q 0 1)) (1 : k)
    refine (show _ = i₀.1 (trivialRep sl2.latticeDatum k q (F sl2.latticeDatum k q 0 1) (1 : k))
      from h2.symm).trans ?_
    rw [trivialRep_F, if_neg one_ne_zero]
    exact map_zero i₀.1
  obtain ⟨c, hc⟩ := exists_eq_smul_F_of_sl2Vect_invariant k q hq hE hF
  have hp : p₀.1 (tensorRep sl2.isFiniteType (sl2.weylRep k q 1 1 rfl) (sl2.weylRep k q 1 1 rfl)
      (F sl2.latticeDatum k q 0 1)
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))) = 0 := by
    have h2 := LinearMap.congr_fun (p₀.2.1 (F sl2.latticeDatum k q 0 1))
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))
    refine (show _ = trivialRep sl2.latticeDatum k q (F sl2.latticeDatum k q 0 1)
      (p₀.1 (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))) from h2).trans ?_
    rw [trivialRep_F, if_neg one_ne_zero]
    rfl
  rw [hc] at h1
  have h3 := (p₀.1.map_smul c _).symm.trans h1
  rw [hp] at h3
  have h4 : (0 : k) = 1 := (smul_zero c).symm.trans h3
  exact zero_ne_one h4

/-- Over `ℂ` at `q = i` the unit object of the monoidal category `Rep_q(SL₂)` is not a direct
summand of the tensor square of `V(1)`. -/
theorem monoidalCategory_not_exists_hom_tensorUnit_retract_I :
    ¬ ∃ (i₀ : (monoidalCategory.tensorUnit :
          LusztigRep sl2 ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) ⟶
        monoidalCategory.tensorObj (weyl sl2 ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 rfl)
          (weyl sl2 ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 rfl))
      (p₀ : monoidalCategory.tensorObj
          (weyl sl2 ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 rfl)
          (weyl sl2 ℂ (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 rfl) ⟶
        (monoidalCategory.tensorUnit :
          LusztigRep sl2 ℂ (Units.mk0 Complex.I Complex.I_ne_zero))),
      i₀ ≫ p₀ = 𝟙 _ :=
  monoidalCategory_not_exists_hom_tensorUnit_retract ℂ (Units.mk0 Complex.I Complex.I_ne_zero)
    (by rw [Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I, add_neg_cancel])

/-- If the flip of the two factors commutes with `E` on the tensor square of `V(1)` then
`q = 1`: indeed `E (e₁ ⊗ e₀) = q • e₀ ⊗ e₀` and `E (e₀ ⊗ e₁) = e₀ ⊗ e₀`. -/
theorem tensorObj_sl2Vect_comm_equivariant_imp
    (h : ∀ t : (Fin 2 → k) ⊗[k] (Fin 2 → k),
      TensorProduct.comm k (Fin 2 → k) (Fin 2 → k)
          ((tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ
            (E sl2.latticeDatum k q 0 1) t) =
        (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ
          (E sl2.latticeDatum k q 0 1) (TensorProduct.comm k (Fin 2 → k) (Fin 2 → k) t)) :
    (q : k) = 1 := by
  have h1 := h (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))
  rw [tensorObj_sl2Vect_E_down_up, map_smul, TensorProduct.comm_tmul, TensorProduct.comm_tmul,
    tensorObj_sl2Vect_E_up_down] at h1
  exact smul_sl2Vect_up_up_injective k (h1.trans (one_smul k _).symm)

/-- The flip of the two factors is not a morphism of the tensor square of `V(1)`: over `ℚ` at
`q = 2` it does not commute with `E`.  (The braiding is not the flip.) -/
theorem tensorObj_sl2Vect_comm_not_equivariant :
    ¬ ∀ t : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ),
      TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)
          ((tensorObj (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)
            (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)).ρ
            (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero) 0 1) t) =
        (tensorObj (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)
            (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)).ρ
          (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero) 0 1)
          (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ) t) := by
  intro h
  have h1 : (2 : ℚ) = 1 :=
    tensorObj_sl2Vect_comm_equivariant_imp ℚ (Units.mk0 2 two_ne_zero) h
  norm_num at h1

/-- The flip of the two factors is no morphism of the monoidal category `Rep_q(SL₂)` from the
tensor square of `V(1)` to itself, over `ℚ` at `q = 2`. -/
theorem monoidalCategory_not_exists_hom_comm :
    ¬ ∃ f : monoidalCategory.tensorObj (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)
          (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl) ⟶
        monoidalCategory.tensorObj (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)
          (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl),
      f.1 = (TensorProduct.comm ℚ (Fin 2 → ℚ) (Fin 2 → ℚ)).toLinearMap := by
  rintro ⟨f, hf⟩
  refine tensorObj_sl2Vect_comm_not_equivariant fun t => ?_
  have h := LinearMap.congr_fun
    (f.2.1 (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero) 0 1)) t
  rw [hf] at h
  exact h

/-- If `E (e₁ ⊗ e₀) = e₀ ⊗ e₀` in the tensor square of `V(1)` then `q = 1`.  As `E e₁ = e₀` and
`E e₀ = 0`, this is the value that the rule `E ⊗ 1 + 1 ⊗ E` of a Lie algebra would give, and
also the one of the opposite coproduct `E ⊗ 1 + K ⊗ E`. -/
theorem tensorObj_sl2Vect_E_primitive_imp
    (h : (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).ρ
        (E sl2.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) =
      (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k))) :
    (q : k) = 1 :=
  smul_sl2Vect_up_up_injective k
    (((tensorObj_sl2Vect_E_down_up k q).symm.trans h).trans (one_smul k _).symm)

/-- The quantum group does not act on a tensor product by the rule `E ⊗ 1 + 1 ⊗ E` of a Lie
algebra, nor through the opposite coproduct: over `ℚ` at `q = 2`, `E (e₁ ⊗ e₀)` is
`2 • e₀ ⊗ e₀` and not `e₀ ⊗ e₀`. -/
theorem tensorObj_sl2Vect_E_ne_primitive :
    (tensorObj (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)
        (weyl sl2 ℚ (Units.mk0 2 two_ne_zero) 1 1 rfl)).ρ
        (E sl2.latticeDatum ℚ (Units.mk0 2 two_ne_zero) 0 1)
        (Pi.single 1 1 ⊗ₜ[ℚ] Pi.single 0 1 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) ≠
      (Pi.single 0 1 ⊗ₜ[ℚ] Pi.single 0 1 : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ)) := by
  intro h
  have h1 : (2 : ℚ) = 1 := tensorObj_sl2Vect_E_primitive_imp ℚ (Units.mk0 2 two_ne_zero) h
  norm_num at h1

/-- Over a nontrivial ring the vector `e₀ ⊗ e₀` of the tensor square of `V(1)`, of degree `2`,
does not have degree `0`. -/
theorem tensorObj_sl2Vect_up_up_not_mem_weight_zero [Nontrivial k] :
    (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) ∉
      (tensorObj (weyl sl2 k q 1 1 rfl) (weyl sl2 k q 1 1 rfl)).weight 0 := by
  intro h
  have hdis := (tensorObj (weyl sl2 k q 1 1 rfl)
    (weyl sl2 k q 1 1 rfl)).iSupIndep_weight.pairwiseDisjoint (show (2 : ℤ) ≠ 0 by norm_num)
  have h0 : (Pi.single 0 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 2 → k) ⊗[k] (Fin 2 → k)) = 0 :=
    Submodule.disjoint_def.mp hdis _ (tensorObj_sl2Vect_mem_weight k q).1 h
  have h1 : (1 : k) = 0 :=
    smul_sl2Vect_up_up_injective k ((one_smul k _).trans (h0.trans (zero_smul k _).symm))
  exact one_ne_zero h1

end SL2

section SL3

open ReductiveDatum RestrictedUq

variable (k : Type u) [CommRing k] (q : kˣ)

/-! ### The tensor square of the vector representation of `SL₃`

The vector representation `sl3Vector k q` of `SL₃` is `k³` with basis `e₀, e₁, e₂` of the
degrees `ϖ₁`, `ϖ₂ - ϖ₁`, `-ϖ₂` (in the basis of the fundamental weights: `(1, 0)`, `(-1, 1)`,
`(0, -1)`), where `E_0 e₁ = e₀` and `E_1 e₂ = e₁`. -/

/-- In the tensor square of the vector representation of `SL₃` each `E_i` acts through
`Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, with its own `K_i` on the second factor:
`E_1 (e₂ ⊗ e₁) = q • e₁ ⊗ e₁`, `E_1 (e₂ ⊗ e₀) = e₁ ⊗ e₀` (the coroot `α_1^∨` vanishes on
`ϖ₁`) and `E_0 (e₁ ⊗ e₁) = q⁻¹ • e₀ ⊗ e₁ + e₁ ⊗ e₀`. -/
theorem tensorObj_sl3Vector_E :
    (tensorObj (sl3Vector k q) (sl3Vector k q)).ρ (E sl3.latticeDatum k q 1 1)
        (Pi.single 2 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) =
      (q : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) ∧
    (tensorObj (sl3Vector k q) (sl3Vector k q)).ρ (E sl3.latticeDatum k q 1 1)
        (Pi.single 2 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) =
      (Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) ∧
    (tensorObj (sl3Vector k q) (sl3Vector k q)).ρ (E sl3.latticeDatum k q 0 1)
        (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) =
      (((q⁻¹ : kˣ) : k) • Pi.single 0 1 ⊗ₜ[k] Pi.single 1 1 +
        Pi.single 1 1 ⊗ₜ[k] Pi.single 0 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) := by
  have h11 : sl3.latticeDatum.root 1 (Sl3Vector.weightCoord 1) = 1 := by decide
  have h10 : sl3.latticeDatum.root 1 (Sl3Vector.weightCoord 0) = 0 := by decide
  have h01 : sl3.latticeDatum.root 0 (Sl3Vector.weightCoord 1) = -1 := by decide
  have e1 := sl3Vector_E_single k q 1
  have e0 := sl3Vector_E_single k q 0
  have n11 := sl3Vector_E_single_of_ne k q 1 (a := 1) (by decide)
  have n10 := sl3Vector_E_single_of_ne k q 1 (a := 0) (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [tensorObj_E_tmul, sl3Vector_K_single, h11, zpow_one, n11, tmul_zero, add_zero]
    exact (congrArg (· ⊗ₜ[k] ((q : k) • (Pi.single 1 1 : Fin 3 → k))) e1).trans
      (tmul_smul _ _ _)
  · rw [tensorObj_E_tmul, sl3Vector_K_single, h10, zpow_zero, Units.val_one, one_smul, n10,
      tmul_zero, add_zero]
    exact congrArg (· ⊗ₜ[k] (Pi.single 0 1 : Fin 3 → k)) e1
  · rw [tensorObj_E_tmul, sl3Vector_K_single, h01, zpow_neg, zpow_one, tmul_smul]
    exact congrArg₂ (fun x y : Fin 3 → k =>
      ((q⁻¹ : kˣ) : k) • x ⊗ₜ[k] (Pi.single 1 1 : Fin 3 → k) +
        (Pi.single 1 1 : Fin 3 → k) ⊗ₜ[k] y) e0 e0

/-- In the tensor square of the vector representation of `SL₃` in the monoidal category
`Rep_q(SL₃)` the degrees add, `e₀ ⊗ e₂` has the degree `ϖ₁ - ϖ₂`, and `E_1` acts with `K_1` on
the second factor: `E_1 (e₂ ⊗ e₁) = q • e₁ ⊗ e₁`. -/
theorem monoidalCategory_tensorObj_sl3Vector :
    (Pi.single 0 1 ⊗ₜ[k] Pi.single 2 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) ∈
        (monoidalCategory.tensorObj (sl3Vector k q) (sl3Vector k q)).weight ![1, -1] ∧
      (monoidalCategory.tensorObj (sl3Vector k q) (sl3Vector k q)).ρ
          (E sl3.latticeDatum k q 1 1)
          (Pi.single 2 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) =
        (q : k) • (Pi.single 1 1 ⊗ₜ[k] Pi.single 1 1 : (Fin 3 → k) ⊗[k] (Fin 3 → k)) := by
  have h := tmul_mem_tensorObj_weight (sl3Vector k q) (sl3Vector k q)
    (sl3Vector_single_mem k q 0 1) (sl3Vector_single_mem k q 2 1)
  rw [show Sl3Vector.weightCoord 0 + Sl3Vector.weightCoord 2 = ![1, -1] by decide] at h
  exact ⟨h, (tensorObj_sl3Vector_E k q).1⟩

end SL3

end

end LusztigRep

end QuantumGroup
