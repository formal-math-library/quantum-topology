import Canon.RepresentationTheory.Soergel.Bimodule.Dihedral
import Canon.RepresentationTheory.Coxeter.ReflectionRepresentation

universe u w₁ w₂

open Module TensorProduct CategoryTheory

namespace CoxeterMatrix.Realization

variable {B : Type u} {M : CoxeterMatrix B} {k : Type w₁} {h : Type w₂} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

private theorem polyAction_one' : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs 1 (SymmetricAlgebra.ι k _ φ) = SymmetricAlgebra.ι k _ φ
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [inv_one, map_one, LinearMap.dualMap_apply, End.one_apply]

private theorem polyAction_mul' (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
    P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

private theorem polyAction_simple_root' (s : B) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      -SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_neg]
  congr 1
  ext v
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, P.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

private theorem polyAction_simple_simple' (s : B) (f : 𝓡) :
    P.polyAction cs (cs.simple s) (P.polyAction cs (cs.simple s) f) = f := by
  rw [← AlgHom.comp_apply, ← polyAction_mul', cs.simple_mul_simple_self, polyAction_one']
  rfl

/-- The simple reflection on linear forms is `φ ↦ φ - ⟨α_s^∨, φ⟩ α_s`: the difference
`φ - s(φ)` is the multiple `⟨α_s^∨, φ⟩ α_s` of the simple root (the Demazure operator sends a
linear form to the constant `⟨α_s^∨, φ⟩`).
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem polyAction_simple_ι_eq_sub_smul_root (s : B) (φ : Dual k h) :
    P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ φ) =
      SymmetricAlgebra.ι k _ φ - φ (P.coroot s) • SymmetricAlgebra.ι k _ (P.root s) := by
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  rw [← map_smul, ← map_sub]
  congr 1
  ext v
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, smul_eq_mul,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- A linear form that vanishes on the coroot `α_s^∨` is `s`-invariant: the hyperplane of such
forms lies in `R^s`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem ι_mem_invariantSubalgebra (s : B) {φ : Dual k h} (hφ : φ (P.coroot s) = 0) :
    SymmetricAlgebra.ι k _ φ ∈ P.invariantSubalgebra cs s := by
  show P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ φ) = SymmetricAlgebra.ι k _ φ
  rw [polyAction_simple_ι_eq_sub_smul_root, hφ, zero_smul, sub_zero]

/-- The trace `f + s(f)` of any polynomial is `s`-invariant.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem add_polyAction_mem_invariantSubalgebra (s : B) (f : 𝓡) :
    f + P.polyAction cs (cs.simple s) f ∈ P.invariantSubalgebra cs s := by
  show P.polyAction cs (cs.simple s) (f + P.polyAction cs (cs.simple s) f) =
    f + P.polyAction cs (cs.simple s) f
  rw [map_add, polyAction_simple_simple', add_comm]

/-- The norm `f · s(f)` of any polynomial is `s`-invariant.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem mul_polyAction_mem_invariantSubalgebra (s : B) (f : 𝓡) :
    f * P.polyAction cs (cs.simple s) f ∈ P.invariantSubalgebra cs s := by
  show P.polyAction cs (cs.simple s) (f * P.polyAction cs (cs.simple s) f) =
    f * P.polyAction cs (cs.simple s) f
  rw [map_mul, polyAction_simple_simple', mul_comm]

/-- The product of the simple root with an anti-invariant polynomial is `s`-invariant:
`α_s · R^{-s} ⊆ R^s`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem root_mul_mem_invariantSubalgebra (s : B) {g : 𝓡}
    (hg : P.polyAction cs (cs.simple s) g = -g) :
    SymmetricAlgebra.ι k _ (P.root s) * g ∈ P.invariantSubalgebra cs s := by
  show P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s) * g) =
    SymmetricAlgebra.ι k _ (P.root s) * g
  rw [map_mul, polyAction_simple_root', hg, neg_mul_neg]

/-- When `2` is a unit in `k`, every polynomial is in exactly one way the sum of an `s`-invariant
and an `s`-anti-invariant polynomial: `R = R^s ⊕ R^{-s}`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem existsUnique_invariant_add_antiInvariant (h2 : IsUnit (2 : k)) (s : B) (f : 𝓡) :
    ∃! p : 𝓡 × 𝓡, p.1 ∈ P.invariantSubalgebra cs s ∧
      P.polyAction cs (cs.simple s) p.2 = -p.2 ∧ f = p.1 + p.2 := by
  obtain ⟨c, hc⟩ := h2.exists_left_inv
  have hc' : (algebraMap k 𝓡 c) * 2 = 1 := by
    rw [← map_ofNat (algebraMap k 𝓡) 2, ← map_mul, hc, map_one]
  have hcan : ∀ x y : 𝓡, x + x = y + y → x = y := fun x y hxy ↦ by
    have h := congrArg (fun z ↦ algebraMap k 𝓡 c * z) hxy
    simp only [← two_mul, ← mul_assoc, hc', one_mul] at h
    exact h
  refine ⟨(algebraMap k 𝓡 c * (f + P.polyAction cs (cs.simple s) f),
    algebraMap k 𝓡 c * (f - P.polyAction cs (cs.simple s) f)), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ c)
      (P.add_polyAction_mem_invariantSubalgebra cs s f)
  · show P.polyAction cs (cs.simple s) (algebraMap k 𝓡 c * (f - P.polyAction cs (cs.simple s) f)) =
      -(algebraMap k 𝓡 c * (f - P.polyAction cs (cs.simple s) f))
    rw [map_mul, AlgHom.commutes, map_sub, polyAction_simple_simple']
    ring
  · show f = algebraMap k 𝓡 c * (f + P.polyAction cs (cs.simple s) f) +
      algebraMap k 𝓡 c * (f - P.polyAction cs (cs.simple s) f)
    linear_combination (-f) * hc'
  · rintro ⟨a, b⟩ ⟨ha, hb, hf⟩
    have ha' : P.polyAction cs (cs.simple s) a = a := ha
    simp only at hb hf
    have hsf : P.polyAction cs (cs.simple s) f = a - b := by
      rw [hf, map_add, ha', hb, sub_eq_add_neg]
    refine Prod.ext (hcan _ _ ?_) (hcan _ _ ?_)
    · show a + a = algebraMap k 𝓡 c * (f + P.polyAction cs (cs.simple s) f) +
        algebraMap k 𝓡 c * (f + P.polyAction cs (cs.simple s) f)
      rw [hsf, hf]
      linear_combination (-2 * a) * hc'
    · show b + b = algebraMap k 𝓡 c * (f - P.polyAction cs (cs.simple s) f) +
        algebraMap k 𝓡 c * (f - P.polyAction cs (cs.simple s) f)
      rw [hsf, hf]
      linear_combination (-2 * b) * hc'

/-- The square of the simple root is `s`-invariant: `α_s² ∈ R^s`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem sq_root_mem_invariantSubalgebra (s : B) :
    SymmetricAlgebra.ι k _ (P.root s) ^ 2 ∈ P.invariantSubalgebra cs s := by
  show P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s) ^ 2) =
    SymmetricAlgebra.ι k _ (P.root s) ^ 2
  rw [map_pow, polyAction_simple_root', neg_sq]

/-- When `2` is a unit in `k`, the simple root is not `s`-invariant: `α_s ∉ R^s`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem root_not_mem_invariantSubalgebra [Nontrivial k] (h2 : IsUnit (2 : k)) (s : B) :
    SymmetricAlgebra.ι k _ (P.root s) ∉ P.invariantSubalgebra cs s := by
  intro hmem
  have hs : P.polyAction cs (cs.simple s) (SymmetricAlgebra.ι k _ (P.root s)) =
      SymmetricAlgebra.ι k _ (P.root s) := hmem
  rw [polyAction_simple_root'] at hs
  have he := congrArg (SymmetricAlgebra.lift (Module.Dual.eval k h (P.coroot s))) hs
  rw [map_neg, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, P.root_coroot] at he
  exact (h2.mul h2).ne_zero (by linear_combination -he)

/-- Over a field `K`, `R^s` is the ring of `s`-invariants `R^{{s}}` of the reflection
representation of the realization (`Representation.polynomialInvariants`): the commutative-ring
definition agrees with the field one.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots,
rt-not-ring-invariants-reflection. -/
theorem invariantSubalgebra_eq_polynomialInvariants {K : Type w₁} {V : Type w₂} [Field K]
    [AddCommGroup V] [Module K V] [Module.Free K V] [Module.Finite K V] (Q : M.Realization K V)
    (s : B) :
    Q.invariantSubalgebra cs s = (Q.representation cs).polynomialInvariants {cs.simple s} := by
  have hact : Q.polyAction cs (cs.simple s) =
      (Q.representation cs).polynomialAction (cs.simple s) := by
    rfl
  ext f
  change Q.polyAction cs (cs.simple s) f = f ↔
    ∀ w ∈ ({cs.simple s} : Set W), (Q.representation cs).polynomialAction w f = f
  rw [hact]
  exact ⟨fun hf w hw ↦ (Set.mem_singleton_iff.mp hw) ▸ hf, fun hf ↦ hf _ rfl⟩

/-- The identity of `R`, from `B_{[]}` to `R_1`. -/
private noncomputable def nilEquiv :
    P.bottSamelson cs [] ≃ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs 1 where
  toFun m := (@id 𝓡 m)
  invFun m := (@id 𝓡 m)
  map_add' _ _ := rfl
  map_smul' r m := by
    have hm : (Algebra.TensorProduct.lmul' (S := 𝓡) k) =
        Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs 1) := by
      apply Algebra.TensorProduct.ext'
      intro a b
      rw [polyAction_one', Algebra.TensorProduct.lmul'_apply_tmul,
        Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply]
    change Algebra.TensorProduct.lmul' (S := 𝓡) k r * (@id 𝓡 m) =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs 1) r * (@id 𝓡 m)
    rw [hm]
  left_inv _ := rfl
  right_inv _ := rfl

/-- The empty dot sequence gives the diagonal bimodule: `B_{[]} ≅ R_1 = R`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem bottSamelson_nil_iso :
    Nonempty (P.bottSamelson cs [] ≅ ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs 1)) := by
  have hm : (Algebra.TensorProduct.lmul' (S := 𝓡) k) =
      Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs 1) := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rw [polyAction_one', Algebra.TensorProduct.lmul'_apply_tmul,
      Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, AlgHom.id_apply]
  let e : P.bottSamelson cs [] ≃ₗ[𝓡 ⊗[k] 𝓡] P.StandardBimodule cs 1 :=
    { toFun := fun m ↦ (@id 𝓡 m)
      invFun := fun m ↦ (@id 𝓡 m)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r m ↦ by
        change Algebra.TensorProduct.lmul' (S := 𝓡) k r * (@id 𝓡 m) =
          Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs 1) r * (@id 𝓡 m)
        rw [hm]
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  exact ⟨e.toModuleIso⟩

/-- Concatenation: `B_{w ++ w'}` is the step functors `B_s ⊗_R -` of the letters of `w`, composed
right to left, applied to `B_{w'}`; for `w = [s₁, …, s_n]`, `B_{w ++ w'} ≅ B_{s₁} ⊗_R ⋯ ⊗_R B_{s_n}
⊗_R B_{w'}`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem bottSamelson_append_iso (w w' : List B) :
    Nonempty (P.bottSamelson cs (w ++ w') ≅
      (w.foldr (fun s F ↦ F ⋙ P.bottSamelsonStep cs s) (𝟭 _)).obj (P.bottSamelson cs w')) := by
  induction w with
  | nil => exact ⟨Iso.refl _⟩
  | cons s w ih => exact ⟨(P.bottSamelsonStep cs s).mapIso ih.some⟩

/-- Every Bott–Samelson bimodule `B_w` surjects onto the standard bimodule `R_x` of the product
`x = s₁ ⋯ s_n` of its dots, by `f₀ ⊗ f₁ ⊗ ⋯ ⊗ f_n ↦ f₀ · s₁(f₁) · (s₁s₂)(f₂) ⋯ x(f_n)`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem exists_bottSamelson_surjective_standardBimodule (w : List B) :
    ∃ φ : P.bottSamelson cs w ⟶ ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs (cs.wordProd w)),
      Function.Surjective φ.hom := by
  suffices H : ∀ w : List B, ∃ φ : P.bottSamelson cs w ⟶
      ModuleCat.of (𝓡 ⊗[k] 𝓡) (P.StandardBimodule cs (cs.wordProd w)),
      ∃ b, (@id 𝓡 (φ.hom b)) = 1 by
    obtain ⟨φ, b, hb⟩ := H w
    refine ⟨φ, fun y ↦ ⟨((@id 𝓡 y) ⊗ₜ[k] (1 : 𝓡)) • b, ?_⟩⟩
    rw [map_smul]
    change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs (cs.wordProd w))
      ((@id 𝓡 y) ⊗ₜ[k] (1 : 𝓡)) * (@id 𝓡 (φ.hom b)) = y
    rw [hb, Algebra.TensorProduct.productMap_apply_tmul, map_one, mul_one, mul_one,
      AlgHom.id_apply]
    rfl
  intro w
  induction w with
  | nil => exact ⟨(P.nilEquiv cs).toModuleIso.hom, (@id 𝓡 1), rfl⟩
  | cons s w ih =>
    obtain ⟨φ, b, hb⟩ := ih
    rw [cs.wordProd_cons]
    let f : P.invariantSubalgebra cs s ⊗[k] 𝓡 →+* 𝓡 ⊗[k] 𝓡 :=
      (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)).toRingHom
    have hkey : ∀ r, P.polyAction cs (cs.simple s)
        (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs (cs.wordProd w))
          (f r)) =
        Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
          (P.polyAction cs (cs.simple s * cs.wordProd w)) (f r) := by
      intro r
      have := congrArg (fun F ↦ F r) (Algebra.TensorProduct.ext' (g :=
        (P.polyAction cs (cs.simple s)).comp ((Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
          (P.polyAction cs (cs.wordProd w))).comp
          (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡))))
        (h := (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
          (P.polyAction cs (cs.simple s * cs.wordProd w))).comp
          (Algebra.TensorProduct.map (P.invariantSubalgebra cs s).val (AlgHom.id k 𝓡)))
        fun a g ↦ by
          have ha : P.polyAction cs (cs.simple s) a = a := a.2
          simp only [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.productMap_apply_tmul, AlgHom.id_apply, map_mul,
            Subalgebra.coe_val, polyAction_mul', ha])
      exact this
    let ψ : (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
          (S := 𝓡 ⊗[k] 𝓡) f).obj (P.bottSamelson cs w) ⟶
        (ModuleCat.restrictScalars (R := P.invariantSubalgebra cs s ⊗[k] 𝓡) (S := 𝓡 ⊗[k] 𝓡)
          f).obj (ModuleCat.of (𝓡 ⊗[k] 𝓡)
          (P.StandardBimodule cs (cs.simple s * cs.wordProd w))) :=
      ConcreteCategory.ofHom
        { toFun := fun n ↦ P.polyAction cs (cs.simple s) (@id 𝓡 (φ.hom n))
          map_add' := fun n n' ↦ by
            have e := φ.hom.map_add (@id (P.bottSamelson cs w) n) (@id (P.bottSamelson cs w) n')
            change P.polyAction cs (cs.simple s) (@id 𝓡 (φ.hom
              (@id (P.bottSamelson cs w) n + @id (P.bottSamelson cs w) n'))) = _
            rw [e]
            exact map_add _ _ _
          map_smul' := fun r n ↦ by
            change P.polyAction cs (cs.simple s)
                (@id 𝓡 (φ.hom (f r • (@id (P.bottSamelson cs w) n)))) =
              Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
                (P.polyAction cs (cs.simple s * cs.wordProd w)) (f r) *
                P.polyAction cs (cs.simple s) (@id 𝓡 (φ.hom n))
            rw [map_smul]
            change P.polyAction cs (cs.simple s)
                (Algebra.TensorProduct.productMap (AlgHom.id k 𝓡)
                  (P.polyAction cs (cs.wordProd w)) (f r) * (@id 𝓡 (φ.hom n))) = _
            rw [map_mul, hkey] }
    let adj := ModuleCat.extendRestrictScalarsAdj (R := P.invariantSubalgebra cs s ⊗[k] 𝓡)
      (S := 𝓡 ⊗[k] 𝓡) f
    refine ⟨(adj.homEquiv _ _).symm ψ, (adj.unit.app _).hom b, ?_⟩
    have hΦ := congrArg (fun g ↦ g.hom b) ((adj.homEquiv _ _).apply_symm_apply ψ)
    change @id 𝓡 (((adj.homEquiv _ _) ((adj.homEquiv _ _).symm ψ)).hom b) = 1
    rw [hΦ]
    change P.polyAction cs (cs.simple s) (@id 𝓡 (φ.hom b)) = 1
    rw [hb, map_one]

/-- The step `B_s ⊗_R -` does not identify the two actions of `R`: when `2` is a unit in `k`, some
element of `B_s = R ⊗_{R^s} R` is moved differently by `α_s ⊗ 1` and `1 ⊗ α_s` (under the
surjection `B_s → R_s` they become `α_s` and `s(α_s) = -α_s`).
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem exists_root_smul_ne_bottSamelson_singleton [Nontrivial k] (h2 : IsUnit (2 : k))
    (s : B) :
    ∃ x : P.bottSamelson cs [s],
      (SymmetricAlgebra.ι k _ (P.root s) ⊗ₜ[k] (1 : 𝓡)) • x ≠
        ((1 : 𝓡) ⊗ₜ[k] SymmetricAlgebra.ι k _ (P.root s)) • x := by
  obtain ⟨φ, hφ⟩ := P.exists_bottSamelson_surjective_standardBimodule cs [s]
  obtain ⟨b, hb⟩ := hφ (@id (P.StandardBimodule cs (cs.wordProd [s])) (1 : 𝓡))
  refine ⟨b, fun he ↦ ?_⟩
  have hφe := congrArg φ.hom he
  rw [map_smul, map_smul, hb] at hφe
  change Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs (cs.wordProd [s]))
      (SymmetricAlgebra.ι k _ (P.root s) ⊗ₜ[k] (1 : 𝓡)) * (1 : 𝓡) =
    Algebra.TensorProduct.productMap (AlgHom.id k 𝓡) (P.polyAction cs (cs.wordProd [s]))
      ((1 : 𝓡) ⊗ₜ[k] SymmetricAlgebra.ι k _ (P.root s)) * (1 : 𝓡) at hφe
  rw [Algebra.TensorProduct.productMap_apply_tmul, Algebra.TensorProduct.productMap_apply_tmul,
    AlgHom.id_apply, AlgHom.id_apply, map_one, mul_one, mul_one, one_mul, mul_one,
    CoxeterSystem.wordProd_singleton, polyAction_simple_root'] at hφe
  have hev := congrArg (SymmetricAlgebra.lift (Module.Dual.eval k h (P.coroot s))) hφe
  rw [map_neg, SymmetricAlgebra.lift_ι_apply, Module.Dual.eval_apply, P.root_coroot] at hev
  exact (h2.mul h2).ne_zero (by linear_combination hev)

/-- The `s`-coloured cap: one arc joining the two bottom boundary points `0, 1`, no top points. -/
def capGraph (s : B) : P.StandardGraph where
  Dart := Fin 2
  opp := Equiv.swap 0 1
  opp_opp d := Equiv.swap_apply_self 0 1 d
  opp_ne d := by fin_cases d <;> decide
  next := Equiv.swap 0 1
  bottom := [0, 1]
  top := []
  boundary_nodup := by decide
  next_boundary := by decide
  color _ := s
  color_opp _ := rfl
  vertex d hd := absurd (by
    fin_cases d <;> simp only [Fin.isValue, List.append_nil, Fin.zero_eta, Fin.mk_one,
      List.mem_cons, zero_ne_one, one_ne_zero, List.not_mem_nil, or_self, or_false, or_true]) hd
  planar := by
    have one_of_mem : ∀ H : Subgroup (Equiv.Perm (Fin 2)), Equiv.swap 0 1 ∈ H →
        Nat.card (MulAction.orbitRel.Quotient H (Fin 2)) = 1 := by
      intro H hH
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ Quotient.sound ?_⟩,
        ⟨Quotient.mk _ 0⟩⟩
      change a ∈ MulAction.orbit H b
      by_cases hab : a = b
      · exact hab ▸ MulAction.mem_orbit_self a
      · refine ⟨⟨Equiv.swap 0 1, hH⟩, ?_⟩
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one, not_true_eq_false, Subgroup.mk_smul,
            Equiv.Perm.smul_def, Equiv.swap_apply_right, Equiv.swap_apply_left] at hab ⊢
    have two_of_bot : ∀ H : Subgroup (Equiv.Perm (Fin 2)), (∀ g ∈ H, g = 1) →
        Nat.card (MulAction.orbitRel.Quotient H (Fin 2)) = 2 := by
      intro H hH
      rw [← Nat.card_eq_of_bijective (fun a : Fin 2 ↦ (Quotient.mk _ a :
        MulAction.orbitRel.Quotient H (Fin 2))) ⟨fun a b hab ↦ ?_, Quotient.mk_surjective⟩,
        Nat.card_eq_fintype_card, Fintype.card_fin]
      obtain ⟨g, hg⟩ := Quotient.exact hab
      have h1 : (g : Equiv.Perm (Fin 2)) = 1 := hH g g.2
      change g • b = a at hg
      rw [Subgroup.smul_def, h1, one_smul] at hg
      exact hg.symm
    rw [one_of_mem _ (Subgroup.mem_zpowers _),
      two_of_bot _ fun g hg ↦ by
        rwa [Equiv.swap_mul_self, Subgroup.zpowers_one_eq_bot, Subgroup.mem_bot] at hg,
      one_of_mem _ (Subgroup.subset_closure
        (by simp only [Fin.isValue, Set.mem_singleton_iff, Set.insert_eq_of_mem]))]
    simp only [Nat.cast_one, Nat.card_eq_fintype_card, Fintype.card_fin, Nat.cast_ofNat, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, EuclideanDomain.div_self, sub_self, zero_add, mul_one]
  Comp := Empty
  root c := c.elim
  root_closed c := c.elim
  root_injective c := c.elim
  root_surjective d hd := (hd d (by
    fin_cases d <;> simp only [Fin.isValue, List.append_nil, Fin.zero_eta, Fin.mk_one,
      List.mem_cons, zero_ne_one, one_ne_zero, List.not_mem_nil, or_self, or_false, or_true])
    (MulAction.mem_orbit_self d)).elim
  Circle := Empty
  circleColor c := c.elim
  place x := x.elim (fun c ↦ c.elim) (fun c ↦ c.elim)
  place_wf := ⟨fun x ↦ by rcases x with c | c <;> exact c.elim⟩
  Box := Empty
  face b := b.elim
  label b := b.elim
  polyDegree b := b.elim
  label_mem b := b.elim

/-- The cap's bottom boundary reads `s s`: it is a morphism out of `B_s ⊗_R B_s`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem capGraph_bottomWord (s : B) : (P.capGraph s).bottomWord = [s, s] := by
  rfl

/-- The cap's top boundary is empty: it is a morphism into `B_{[]} = R`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem capGraph_topWord (s : B) : (P.capGraph s).topWord = [] := by
  rfl

/-- A group generated by `S` acting on `α` has `n` orbits when `c : α → Fin n` is invariant under
`S` and `r` picks in each fibre of `c` a point whose orbit is that fibre. -/
private theorem card_orbitRel_closure_eq {α : Type*} {n : ℕ} {S : Set (Equiv.Perm α)}
    (c : α → Fin n) (hc : ∀ g ∈ S, ∀ a, c (g a) = c a) (r : Fin n → α) (hr : ∀ i, c (r i) = i)
    (hs : ∀ a, a ∈ MulAction.orbit (Subgroup.closure S) (r (c a))) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.closure S) α) = n := by
  have hH : ∀ g ∈ Subgroup.closure S, ∀ a, c (g a) = c a := by
    intro g hg
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact hc g hg
    | one => exact fun a ↦ rfl
    | mul g g' _ _ ihg ihg' => exact fun a ↦ (ihg (g' a)).trans (ihg' a)
    | inv g _ ihg => exact fun a ↦ by rw [← ihg (g⁻¹ a)]; exact congrArg c (g.apply_symm_apply a)
  rw [← Nat.card_eq_of_bijective (fun i : Fin n ↦ (Quotient.mk _ (r i) :
    MulAction.orbitRel.Quotient (Subgroup.closure S) α)) ⟨fun i j hij ↦ ?_, fun x ↦ ?_⟩,
    Nat.card_eq_fintype_card, Fintype.card_fin]
  · obtain ⟨g, hg⟩ := Quotient.exact hij
    change (g : Equiv.Perm α) (r j) = r i at hg
    rw [← hr i, ← hr j, ← hg, hH g g.2]
  · induction x using Quotient.inductionOn with
    | h a => exact ⟨c a, (Quotient.sound (hs a)).symm⟩

private theorem mem_orbit_closure_of_apply_eq {α : Type*} {S : Set (Equiv.Perm α)} {a b : α}
    (g : Equiv.Perm α) (hg : g ∈ Subgroup.closure S) (h : g b = a) :
    a ∈ MulAction.orbit (Subgroup.closure S) b :=
  ⟨⟨g, hg⟩, h⟩

/-- The identity of `B_{[s, t]}`: two vertical strands, coloured `s` (left) and `t` (right). The
darts `0, 1` are the bottom points left to right and `3, 2` the top points left to right, so the
boundary vertex `∞` is `0 → 1 → 2 → 3` and each strand joins `d` to `3 - d`. -/
def twoStrandGraph (s t : B) : P.StandardGraph where
  Dart := Fin 4
  opp := Fin.revPerm
  opp_opp d := by fin_cases d <;> decide
  opp_ne d := by fin_cases d <;> decide
  next := finRotate 4
  bottom := [0, 1]
  top := [3, 2]
  boundary_nodup := by decide
  next_boundary := by decide
  color := ![s, t, t, s]
  color_opp d := by fin_cases d <;> rfl
  vertex d hd := absurd (by fin_cases d <;> decide) hd
  planar := by
    have hV : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure {finRotate 4}) (Fin 4)) = 1 :=
      card_orbitRel_closure_eq (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun _ ↦ 0)
        (fun i ↦ Subsingleton.elim _ i) fun a ↦
          mem_orbit_closure_of_apply_eq (finRotate 4 ^ (a : ℕ))
            (pow_mem (Subgroup.subset_closure (Set.mem_singleton _)) _) (by revert a; decide)
    have hF : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure {finRotate 4 * (Fin.revPerm : Equiv.Perm (Fin 4))}) (Fin 4)) = 3 :=
      card_orbitRel_closure_eq (![0, 1, 2, 1] : Fin 4 → Fin 3) (fun g hg ↦ by
          rw [Set.mem_singleton_iff.mp hg]; decide) ![0, 1, 2] (by decide) fun a ↦ by
        fin_cases a
        · exact MulAction.mem_orbit_self _
        · exact MulAction.mem_orbit_self _
        · exact MulAction.mem_orbit_self _
        · exact mem_orbit_closure_of_apply_eq _
            (Subgroup.subset_closure (Set.mem_singleton _)) (by decide)
    have hC : Nat.card (MulAction.orbitRel.Quotient
        (Subgroup.closure {finRotate 4, (Fin.revPerm : Equiv.Perm (Fin 4))}) (Fin 4)) = 1 :=
      card_orbitRel_closure_eq (fun _ ↦ 0) (fun _ _ _ ↦ rfl) (fun _ ↦ 0)
        (fun i ↦ Subsingleton.elim _ i) fun a ↦
          mem_orbit_closure_of_apply_eq (finRotate 4 ^ (a : ℕ))
            (pow_mem (Subgroup.subset_closure (Set.mem_insert _ _)) _) (by revert a; decide)
    rw [Subgroup.zpowers_eq_closure, Subgroup.zpowers_eq_closure, hV, hF, hC,
      Nat.card_eq_fintype_card, Fintype.card_fin]
    decide
  Comp := Empty
  root c := c.elim
  root_closed c := c.elim
  root_injective c := c.elim
  root_surjective d hd := (hd d (by fin_cases d <;> decide) (MulAction.mem_orbit_self d)).elim
  Circle := Empty
  circleColor c := c.elim
  place x := x.elim (fun c ↦ c.elim) (fun c ↦ c.elim)
  place_wf := ⟨fun x ↦ by rcases x with c | c <;> exact c.elim⟩
  Box := Empty
  face b := b.elim
  label b := b.elim
  polyDegree b := b.elim
  label_mem b := b.elim

/-- The identity of `B_{[s, t]}` has bottom word `s t`, read left to right.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem twoStrandGraph_bottomWord (s t : B) : (P.twoStrandGraph s t).bottomWord = [s, t] := by
  rfl

/-- The identity of `B_{[s, t]}` has top word `s t`, read left to right.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem twoStrandGraph_topWord (s t : B) : (P.twoStrandGraph s t).topWord = [s, t] := by
  rfl

/-- The empty standard graph: no darts, no components, no circles, no boxes. -/
def emptyGraph : P.StandardGraph where
  Dart := Empty
  opp := 1
  opp_opp d := d.elim
  opp_ne d := d.elim
  next := 1
  bottom := []
  top := []
  boundary_nodup := List.nodup_nil
  next_boundary := rfl
  color d := d.elim
  color_opp d := d.elim
  vertex d := d.elim
  planar := by
    simp only [Nat.card_of_isEmpty, CharP.cast_eq_zero, EuclideanDomain.zero_div, sub_self,
      add_zero, mul_zero]
  Comp := Empty
  root c := c.elim
  root_closed c := c.elim
  root_injective c := c.elim
  root_surjective d := d.elim
  Circle := Empty
  circleColor c := c.elim
  place x := x.elim (fun c ↦ c.elim) (fun c ↦ c.elim)
  place_wf := ⟨fun x ↦ by rcases x with c | c <;> exact c.elim⟩
  Box := Empty
  face b := b.elim
  label b := b.elim
  polyDegree b := b.elim
  label_mem b := b.elim

/-- The empty graph has the empty bottom word: it is a morphism out of `B_{[]} = R`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem emptyGraph_bottomWord : P.emptyGraph.bottomWord = [] := by
  rfl

/-- The empty graph has the empty top word: it is a morphism into `B_{[]} = R`.
Catalogue: rt-not-encoding-bott-samelson-bimodule-colored-dots. -/
theorem emptyGraph_topWord : P.emptyGraph.topWord = [] := by
  rfl

end CoxeterMatrix.Realization
