import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Central
import Canon.RepresentationTheory.GeometricLanglands.CriticalLevel.Center
import Canon.LinearAlgebra.TateVectorSpace.LieAlgebra

universe u v

open TensorProduct LieModule.Cohomology

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace LieAlgebra

variable (k : Type u) [Field k] {g : Type v} [LieRing g] [LieAlgebra k g]

section Level

variable [CharZero k]

/-- The Cartan subalgebra `(h ⊗ 1) ⊕ kL₀ ⊕ k1` of `b_g' = kL₀ ⋉ ĝ_Φ` (for `h ⊆ g` a Cartan
subalgebra): the `(u + λ1, rL₀)` with `u ∈ h ⊗ 1`. Weights are its `k`-linear dual.
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p.190.
Catalogue: rt-def-extended-kac-moody-algebra. -/
def ExtendedKacMoody.cartan (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (h : LieSubalgebra k g) : Submodule k (ExtendedKacMoody k Φ hΦ hΦs) where
  carrier := {x | ((ofProd _).symm (SemiDirectSum.left x)).1 ∈
    h.toSubmodule.map (TensorProduct.mk k (LaurentSeries k) g 1)}
  zero_mem' := by simp only [Set.mem_ofPred_eq, SemiDirectSum.zero_eq_mk, of_symm_zero,
    Prod.fst_zero, zero_mem]
  add_mem' hx hy := by simpa only [Set.mem_ofPred_eq, SemiDirectSum.add_eq_mk, of_symm_add,
    Prod.fst_add] using add_mem hx hy
  smul_mem' c x hx := by simpa only [Set.mem_ofPred_eq, SemiDirectSum.smul_eq_mk, of_symm_smul,
    Prod.smul_fst] using Submodule.smul_mem _ c hx

/-- The weight `δ` dual to `L₀`: `(u + λ1, rL₀) ↦ r`, i.e. `δ = (0, 1)` (`h`-part `0`, `L₀`-value
`1`, vanishing on `1`).
See more: Frenkel, Langlands correspondence for loop groups, §6.3, unnumbered, p.190.
Catalogue: rt-def-extended-kac-moody-algebra. -/
def ExtendedKacMoody.delta (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (h : LieSubalgebra k g) : Module.Dual k (cartan k Φ hΦ hΦs h) where
  toFun x := SemiDirectSum.right (x : ExtendedKacMoody k Φ hΦ hΦs)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The central element `1 = (0, 1)` of `ĝ_κ = 𝔤((t)) ⊕ k·1`: Center's `FormalAffineKacMoody.one`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-universal-enveloping-algebra-modulo. -/
abbrev kacMoodyCentral (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    center k (ofTwoCocycle (kacMoodyCocycle k g κ hκ hκs)) :=
  FormalAffineKacMoody.one k g κ hκ hκs

/-- `U(ĝ_κ)/(1 - 1)`, written `U(ĝ_κ)` (Frenkel) or `U_κ(ĝ)` (Frenkel–Gaitsgory): through it acts
`U(ĝ_κ)` on every `ĝ_κ`-module on which `1` acts as the identity. Center's
`FormalAffineKacMoody.Enveloping`.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-universal-enveloping-algebra-modulo. -/
abbrev KacMoodyEnvelopingAlgebra (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g)
    (hκs : κ.IsSymm) : Type _ :=
  FormalAffineKacMoody.Enveloping k g κ hκ hκs

end Level

/-- The image `u ↦ ι(u, 0)` of `𝔤((t))` in `U⁰ = U(𝔤̂)/(1 - 1)`, for `𝔤̂ = 𝔤((t)) ⊕ k·1` given by a
cocycle `c` with central element `one`: `f ⊗ a ↦ J^a ⊗ f`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
def _root_.NormalizedEnvelopingAlgebra.loop
    {c : twoCocycle k (formalLoopAlgebra k g) (TrivialLieModule k (formalLoopAlgebra k g) k)}
    (one : center k (ofTwoCocycle c)) :
    formalLoopAlgebra k g →ₗ[k] NormalizedEnvelopingAlgebra k one :=
  (NormalizedEnvelopingAlgebra.mk k one).toLinearMap ∘ₗ
    (UniversalEnvelopingAlgebra.ι k : ofTwoCocycle c →ₗ⁅k⁆ _).toLinearMap ∘ₗ
    { toFun := fun u => ofProd c (u, 0)
      map_add' := fun u v => by rw [← of_add, Prod.mk_add_mk, add_zero]
      map_smul' := fun r u => by rw [← of_smul, Prod.smul_mk, smul_zero, RingHom.id_apply] }

/-- Right multiplication on `A` is continuous for a chain of left ideals `J_n`: for `b ∈ A` and
`n` there is `m` with `J_m·b ⊆ J_n` (for `U_κ(ĝ)` and `J_n = U_κ(ĝ)·(g ⊗ tⁿk[[t]])`, from the
continuity of the bracket and of the cocycle). It makes `lim_n A/J_n` an algebra.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
class IsRightContinuousChain {A : Type*} [Ring A] (J : ℕ → Submodule A A) : Prop where
  /-- For `b` and `n` there is `m` with `J_m·b ⊆ J_n`. -/
  exists_mul_mem (b : A) (n : ℕ) : ∃ m : ℕ, ∀ j ∈ J m, j * b ∈ J n

/-- For `A` commutative the left ideals are two-sided, and `m = n` serves.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance IsRightContinuousChain.ofCommRing {A : Type*} [CommRing A] (J : ℕ → Submodule A A) :
    IsRightContinuousChain J :=
  ⟨fun b n => ⟨n, fun j hj => by rw [mul_comm]; exact Submodule.smul_mem _ b hj⟩⟩

/-- `lim_n A/J_n` for a decreasing chain of left ideals `J_n`: the compatible families `(x_n)`,
`x_n ∈ A/J_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
def leftIdealCompletion {A : Type*} [Ring A] (J : ℕ → Submodule A A) (hJ : Antitone J) :
    Submodule A (∀ n : ℕ, A ⧸ J n) where
  carrier := {x | ∀ m n : ℕ, ∀ hmn : m ≤ n, Submodule.factor (hJ hmn) (x n) = x m}
  zero_mem' _ _ _ := map_zero _
  add_mem' hx hy m n h := by simp only [Pi.add_apply, map_add, hx m n h, hy m n h]
  smul_mem' c x hx m n h := by simp only [Pi.smul_apply, map_smul, hx m n h]

namespace leftIdealCompletion

variable {A : Type*} [Ring A] {J : ℕ → Submodule A A} {hJ : Antitone J}

/-- The inverse-limit topology on `lim_n A/J_n`, each `A/J_n` discrete.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance instTopologicalSpace : TopologicalSpace (leftIdealCompletion J hJ) :=
  .induced Subtype.val (@Pi.topologicalSpace _ _ fun _ => ⊥)

variable [IsRightContinuousChain J]

/-- Auxiliary to the product: the `n`-th component of `x · y` is `x_m · b`, `b` a lift of `y_n`
and `m` as in `IsRightContinuousChain` for `b` and `n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
def mulAux (x y : leftIdealCompletion J hJ) (n : ℕ) : A ⧸ J n :=
  Submodule.Quotient.mk ((Submodule.Quotient.mk_surjective _ (x.1
    (IsRightContinuousChain.exists_mul_mem (J := J)
      (Submodule.Quotient.mk_surjective _ (y.1 n)).choose n).choose)).choose *
    (Submodule.Quotient.mk_surjective _ (y.1 n)).choose)

section RingObligations

omit [IsRightContinuousChain J] in
/-- A lift `c` of `x_n` is a lift of `x_m` for `m ≤ n` (compatibility).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mk_eq_of_le (x : leftIdealCompletion J hJ) {m n : ℕ} (h : m ≤ n) {c : A}
    (hc : Submodule.Quotient.mk c = x.1 n) : Submodule.Quotient.mk c = x.1 m := by
  rw [← x.2 m n h, ← hc]
  exact (Submodule.factor_mk _ _).symm

omit [IsRightContinuousChain J] in
/-- `J_{m₂}·b ⊆ J_n` and `J_{m₁} ⊆ J_{m₂}` give `J_{m₁}·b ⊆ J_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mul_mem_of_le {m₁ m₂ n : ℕ} (h : J m₁ ≤ J m₂) {b : A}
    (h₂ : ∀ j ∈ J m₂, j * b ∈ J n) : ∀ j ∈ J m₁, j * b ∈ J n :=
  fun j hj => h₂ j (h hj)

omit [IsRightContinuousChain J] in
/-- The class of `c·b` in `A/J_n` does not depend on the lifts `b` of `y_n` and `c`
of `x_m`, nor on `m` with `J_m·b ⊆ J_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mk_mul_eq (x : leftIdealCompletion J hJ) {n : ℕ} {b b' : A} {y : A ⧸ J n}
    (hb : Submodule.Quotient.mk b = y) (hb' : Submodule.Quotient.mk b' = y) {m₁ m₂ : ℕ}
    (h₁ : ∀ j ∈ J m₁, j * b ∈ J n) (h₂ : ∀ j ∈ J m₂, j * b' ∈ J n) {c c' : A}
    (hc : Submodule.Quotient.mk c = x.1 m₁) (hc' : Submodule.Quotient.mk c' = x.1 m₂) :
    (Submodule.Quotient.mk (c * b) : A ⧸ J n) = Submodule.Quotient.mk (c' * b') := by
  obtain ⟨c₁, hc₁⟩ := Submodule.Quotient.mk_surjective _ (x.1 (max m₁ m₂))
  have e₁ := (Submodule.Quotient.eq _).1 (hc.trans (mk_eq_of_le x (le_max_left _ _) hc₁).symm)
  have e₂ := (Submodule.Quotient.eq _).1 ((mk_eq_of_le x (le_max_right _ _) hc₁).trans hc'.symm)
  have e₃ := (Submodule.Quotient.eq _).1 (hb.trans hb'.symm)
  rw [Submodule.Quotient.eq, show c * b - c' * b' = (c - c₁) * b + c₁ • (b - b') + (c₁ - c') * b'
    by simp only [smul_eq_mul, sub_mul, mul_sub]; abel]
  exact add_mem (add_mem (h₁ _ e₁) (Submodule.smul_mem _ _ e₃)) (h₂ _ e₂)

/-- `mulAux x y n` is the class of `c·b` for any admissible lifts `b`, `c` and `m`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mulAux_eq (x y : leftIdealCompletion J hJ) {n : ℕ} {b : A}
    (hb : Submodule.Quotient.mk b = y.1 n) {m : ℕ} (hm : ∀ j ∈ J m, j * b ∈ J n) {c : A}
    (hc : Submodule.Quotient.mk c = x.1 m) : mulAux x y n = Submodule.Quotient.mk (c * b) :=
  mk_mul_eq x (Submodule.Quotient.mk_surjective _ (y.1 n)).choose_spec hb
    (IsRightContinuousChain.exists_mul_mem (J := J) _ n).choose_spec hm
    (Submodule.Quotient.mk_surjective _ (x.1 _)).choose_spec hc

/-- The product of `lim_n A/J_n`, the family `(mulAux x y n)_n`, which is compatible.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private def mul' (x y : leftIdealCompletion J hJ) : leftIdealCompletion J hJ :=
  ⟨mulAux x y, fun m n h => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
    obtain ⟨m', h'⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b n
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 m')
    rw [mulAux_eq x y hb h' hc, mulAux_eq x y (mk_eq_of_le y h hb)
      (fun j hj => hJ h (h' j hj)) hc]
    exact Submodule.factor_mk _ _⟩

omit [IsRightContinuousChain J] in
/-- The unit of `lim_n A/J_n`, the constant family of classes of `1`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private def one' : leftIdealCompletion J hJ :=
  ⟨fun _ => Submodule.Quotient.mk 1, fun _ _ _ => Submodule.factor_mk _ _⟩

/-- The `n`-th component of `mul' x y` is the class of `c·b` for admissible lifts.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mul_val_eq (x y : leftIdealCompletion J hJ) {n : ℕ} {b : A}
    (hb : Submodule.Quotient.mk b = y.1 n) {m : ℕ} (hm : ∀ j ∈ J m, j * b ∈ J n) {c : A}
    (hc : Submodule.Quotient.mk c = x.1 m) : (mul' x y).1 n = Submodule.Quotient.mk (c * b) :=
  mulAux_eq x y hb hm hc

/-- `mul'` is associative.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mul_assoc' (x y z : leftIdealCompletion J hJ) :
    mul' (mul' x y) z = mul' x (mul' y z) :=
  Subtype.ext <| funext fun n => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) c n
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 m₁)
    obtain ⟨m₂, h₂⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b m₁
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 m₂)
    rw [mul_val_eq _ _ hc h₁ (mul_val_eq x y hb h₂ hd).symm,
      mul_val_eq x (mul' y z) (mul_val_eq y z hc h₁ hb).symm
        (fun j hj => by rw [← mul_assoc]; exact h₁ _ (h₂ j hj)) hd, mul_assoc]

/-- `one'` is a left unit for `mul'`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem one_mul' (x : leftIdealCompletion J hJ) : mul' one' x = x :=
  Subtype.ext <| funext fun n => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b n
    rw [mul_val_eq _ _ hb h₁ (c := 1) rfl, one_mul, hb]

/-- `one'` is a right unit for `mul'`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mul_one' (x : leftIdealCompletion J hJ) : mul' x one' = x :=
  Subtype.ext <| funext fun n => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    rw [mul_val_eq _ _ (b := 1) rfl (fun j hj => by rwa [mul_one]) hc, mul_one, hc]

/-- `mul'` distributes over addition on the left.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem left_distrib' (x y z : leftIdealCompletion J hJ) :
    mul' x (y + z) = mul' x y + mul' x z :=
  Subtype.ext <| funext fun n => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b n
    obtain ⟨m₂, h₂⟩ := IsRightContinuousChain.exists_mul_mem (J := J) c n
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 (max m₁ m₂))
    have k₁ := mul_mem_of_le (hJ (le_max_left m₁ m₂)) h₁
    have k₂ := mul_mem_of_le (hJ (le_max_right m₁ m₂)) h₂
    have hbc : Submodule.Quotient.mk (b + c) = (y + z).1 n := by
      rw [Submodule.coe_add, Pi.add_apply, ← hb, ← hc, Submodule.Quotient.mk_add]
    rw [Submodule.coe_add, Pi.add_apply,
      mul_val_eq x _ hbc (fun j hj => by rw [mul_add]; exact add_mem (k₁ j hj) (k₂ j hj)) hd,
      mul_val_eq x y hb k₁ hd, mul_val_eq x z hc k₂ hd, mul_add, Submodule.Quotient.mk_add]

/-- `mul'` distributes over addition on the right.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem right_distrib' (x y z : leftIdealCompletion J hJ) :
    mul' (x + y) z = mul' x z + mul' y z :=
  Subtype.ext <| funext fun n => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (z.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) c n
    obtain ⟨d, hd⟩ := Submodule.Quotient.mk_surjective _ (x.1 m₁)
    obtain ⟨e, he⟩ := Submodule.Quotient.mk_surjective _ (y.1 m₁)
    have hde : Submodule.Quotient.mk (d + e) = (x + y).1 m₁ := by
      rw [Submodule.coe_add, Pi.add_apply, ← hd, ← he, Submodule.Quotient.mk_add]
    rw [Submodule.coe_add, Pi.add_apply, mul_val_eq _ z hc h₁ hde, mul_val_eq x z hc h₁ hd,
      mul_val_eq y z hc h₁ he, add_mul, Submodule.Quotient.mk_add]

/-- `mul' 0 x = 0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem zero_mul' (x : leftIdealCompletion J hJ) : mul' 0 x = 0 :=
  Subtype.ext <| funext fun n => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b n
    rw [mul_val_eq _ _ hb h₁ (c := 0) ((Submodule.Quotient.mk_zero _).trans rfl), zero_mul,
      Submodule.Quotient.mk_zero, Submodule.coe_zero, Pi.zero_apply]

/-- `mul' x 0 = 0`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mul_zero' (x : leftIdealCompletion J hJ) : mul' x 0 = 0 :=
  Subtype.ext <| funext fun n => by
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 n)
    rw [mul_val_eq _ _ (b := 0) ((Submodule.Quotient.mk_zero _).trans rfl)
      (fun j _ => by rw [mul_zero]; exact zero_mem _) hc, mul_zero, Submodule.Quotient.mk_zero,
      Submodule.coe_zero, Pi.zero_apply]

/-- `mul' (r • x) y = r • mul' x y` for `r ∈ k`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem smul_mul' [Algebra k A] (r : k) (x y : leftIdealCompletion J hJ) :
    mul' (r • x) y = r • mul' x y :=
  Subtype.ext <| funext fun n => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b n
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 m₁)
    have hrc : Submodule.Quotient.mk (r • c) = (r • x).1 m₁ := by
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ← hc, Submodule.Quotient.mk_smul]
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_val_eq _ y hb h₁ hrc,
      mul_val_eq x y hb h₁ hc, smul_mul_assoc, Submodule.Quotient.mk_smul]

/-- `mul' x (r • y) = r • mul' x y` for `r ∈ k`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem mul_smul' [Algebra k A] (r : k) (x y : leftIdealCompletion J hJ) :
    mul' x (r • y) = r • mul' x y :=
  Subtype.ext <| funext fun n => by
    obtain ⟨b, hb⟩ := Submodule.Quotient.mk_surjective _ (y.1 n)
    obtain ⟨m₁, h₁⟩ := IsRightContinuousChain.exists_mul_mem (J := J) b n
    obtain ⟨c, hc⟩ := Submodule.Quotient.mk_surjective _ (x.1 m₁)
    have hrb : Submodule.Quotient.mk (r • b) = (r • y).1 n := by
      rw [Submodule.coe_smul_of_tower, Pi.smul_apply, ← hb, Submodule.Quotient.mk_smul]
    rw [Submodule.coe_smul_of_tower, Pi.smul_apply, mul_val_eq x _ hrb (fun j hj => by
        rw [mul_smul_comm]; exact Submodule.smul_of_tower_mem _ r (h₁ j hj)) hc,
      mul_val_eq x y hb h₁ hc, mul_smul_comm, Submodule.Quotient.mk_smul]

end RingObligations

/-- The product of `lim_n A/J_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance instMul : Mul (leftIdealCompletion J hJ) :=
  ⟨mul'⟩

omit [IsRightContinuousChain J] in
/-- The unit of `lim_n A/J_n`, the constant family `1`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance instOne : One (leftIdealCompletion J hJ) :=
  ⟨one'⟩

/-- The ring `lim_n A/J_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance instRing : Ring (leftIdealCompletion J hJ) where
  __ := (inferInstance : AddCommGroup (leftIdealCompletion J hJ))
  mul x y := x * y
  one := 1
  mul_assoc := mul_assoc'
  one_mul := one_mul'
  mul_one := mul_one'
  left_distrib := left_distrib'
  right_distrib := right_distrib'
  zero_mul := zero_mul'
  mul_zero := mul_zero'

/-- The `k`-algebra `lim_n A/J_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance instAlgebra [Algebra k A] : Algebra k (leftIdealCompletion J hJ) :=
  Algebra.ofModule (smul_mul' k) (mul_smul' k)

end leftIdealCompletion

/-- The left ideal `A·φ(g ⊗ tⁿk[[t]])` of `A`, for `φ : 𝔤((t)) → A`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
abbrev loopIdeal {A : Type*} [Ring A] [Algebra k A] (φ : formalLoopAlgebra k g →ₗ[k] A) (n : ℕ) :
    Submodule A A :=
  Submodule.span A (φ '' loopCongruence k g n)

/-- `lim_n A/A·φ(g ⊗ tⁿk[[t]])`: the compatible families `(x_n)`, `x_n ∈ A/A·φ(g ⊗ tⁿk[[t]])`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
abbrev loopCompletion {A : Type*} [Ring A] [Algebra k A] (φ : formalLoopAlgebra k g →ₗ[k] A) :
    Submodule A (∀ n : ℕ, A ⧸ loopIdeal k φ n) :=
  leftIdealCompletion (loopIdeal k φ) fun m n hmn =>
    Submodule.span_mono (Set.image_mono (show loopCongruence k g n ≤ loopCongruence k g m from
      Submodule.span_mono fun _ ⟨f, a, hf, hv⟩ => ⟨f, a, fun i hi => hf i (by omega), hv⟩))

/-- The ring `lim_n A/A·φ(g ⊗ tⁿk[[t]])` (that of `leftIdealCompletion`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance loopCompletion.instRing {A : Type*} [Ring A] [Algebra k A]
    (φ : formalLoopAlgebra k g →ₗ[k] A) [IsRightContinuousChain (loopIdeal k φ)] :
    Ring (loopCompletion k φ) :=
  leftIdealCompletion.instRing

/-- The `k`-algebra `lim_n A/A·φ(g ⊗ tⁿk[[t]])` (that of `leftIdealCompletion`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance loopCompletion.instAlgebra {A : Type*} [Ring A] [Algebra k A]
    (φ : formalLoopAlgebra k g →ₗ[k] A) [IsRightContinuousChain (loopIdeal k φ)] :
    Algebra k (loopCompletion k φ) :=
  leftIdealCompletion.instAlgebra k

/-- The inverse-limit topology on `lim_n A/A·φ(g ⊗ tⁿk[[t]])`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance loopCompletion.instTopologicalSpace {A : Type*} [Ring A] [Algebra k A]
    (φ : formalLoopAlgebra k g →ₗ[k] A) : TopologicalSpace (loopCompletion k φ) :=
  leftIdealCompletion.instTopologicalSpace

/-- The map `A → lim_n A/A·φ(g ⊗ tⁿk[[t]])`, `y ↦ (y mod A·φ(g ⊗ tⁿk[[t]]))_n`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
def loopCompletion.of {A : Type*} [Ring A] [Algebra k A] (φ : formalLoopAlgebra k g →ₗ[k] A)
    (y : A) : loopCompletion k φ :=
  ⟨fun _ => Submodule.Quotient.mk y, fun _ _ _ => rfl⟩

section Level

variable [CharZero k]

section Continuity

set_option hygiene false in
local notation "𝓛" => formalLoopAlgebra k g
set_option hygiene false in
local notation "𝔠" => kacMoodyCocycle k g Φ hΦ hΦs
set_option hygiene false in
local notation "ιᵤ" => UniversalEnvelopingAlgebra.ι k

omit [CharZero k] in
/-- If `f` vanishes below `a` and `h` below `b`, then `f·h` vanishes below `a + b`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem coeff_mul_eq_zero {f h : LaurentSeries k} {a b : ℤ}
    (hf : ∀ n < a, f.coeff n = 0) (hh : ∀ n < b, h.coeff n = 0) :
    ∀ n < a + b, (f * h).coeff n = 0 := by
  intro n hn
  rcases eq_or_ne f 0 with rfl | hf0
  · rw [zero_mul, HahnSeries.coeff_zero]
  rcases eq_or_ne h 0 with rfl | hh0
  · rw [mul_zero, HahnSeries.coeff_zero]
  have h1 : a ≤ f.order := le_of_not_gt fun hlt =>
    hf0 (HahnSeries.coeff_order_eq_zero.1 (hf _ hlt))
  have h2 : b ≤ h.order := le_of_not_gt fun hlt =>
    hh0 (HahnSeries.coeff_order_eq_zero.1 (hh _ hlt))
  exact HahnSeries.coeff_eq_zero_of_lt_order (by rw [HahnSeries.order_mul hf0 hh0]; omega)

/-- For `v ∈ 𝔤((t))` and `n` some `m ≥ n` has `[g ⊗ tᵐk[[t]], v] ⊆ g ⊗ tⁿk[[t]]`
with the cocycle vanishing on `(g ⊗ tᵐk[[t]], v)`: the bracket and the cocycle are continuous.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem exists_lie_cocycle_eq_zero (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (v : formalLoopAlgebra k g) (n : ℕ) :
    ∃ m : ℕ, n ≤ m ∧ ∀ u ∈ loopCongruence k g m, ⁅u, v⁆ ∈ loopCongruence k g n ∧
      (kacMoodyCocycle k g Φ hΦ hΦs : formalLoopAlgebra k g →ₗ[k] formalLoopAlgebra k g →ₗ[k]
        TrivialLieModule k (formalLoopAlgebra k g) k) u v = 0 := by
  induction v using TensorProduct.induction_on with
  | zero =>
    refine ⟨n, le_rfl, fun u _ => ⟨?_, map_zero _⟩⟩
    have e : ⁅u, (0 : 𝓛)⁆ = 0 := lie_zero (L := 𝓛) (M := 𝓛) u
    rw [e]; exact zero_mem _
  | tmul h y =>
    obtain ⟨a₀, ha₀⟩ : ∃ a₀ : ℤ, ∀ i < a₀, h.coeff i = 0 :=
      ⟨h.order, fun i hi => HahnSeries.coeff_eq_zero_of_lt_order hi⟩
    refine ⟨n + (-a₀).toNat + 1, by omega, fun u hu => ?_⟩
    induction hu using Submodule.span_induction with
    | mem u hu =>
      obtain ⟨f, x, hf, rfl⟩ := hu
      have hfh := coeff_mul_eq_zero k hf ha₀
      have hc : ∀ i < ((n : ℕ) : ℤ), (f * h).coeff i = 0 := fun i hi =>
        hfh i (by push_cast at hi ⊢; omega)
      refine ⟨Submodule.subset_span ⟨f * h, ⁅x, y⁆, hc, rfl⟩, ?_⟩
      have hE : ∀ i < ((n + (-a₀).toNat + 1 : ℕ) : ℤ),
          (LaurentSeries.eulerDerivation k f).coeff i = 0 := fun i hi => by
        change (i : k) * f.coeff i = 0
        rw [hf i hi, mul_zero]
      have h0 := coeff_mul_eq_zero k hE ha₀ 0 (by push_cast; omega)
      change (((LaurentSeries.residuePairing k).tmul Φ).compr₂
        (TrivialLieModule.equiv k (LaurentSeries k ⊗[k] g) k).symm.toLinearMap) (f ⊗ₜ[k] x)
          (h ⊗ₜ[k] y) = 0
      rw [LinearMap.compr₂_apply, LinearMap.BilinForm.tensorDistrib_tmul, smul_eq_mul]
      change (TrivialLieModule.equiv k _ k).symm
        (Φ x y * (LaurentSeries.eulerDerivation k f * h).coeff 0) = 0
      rw [h0, mul_zero]
      rfl
    | zero =>
      have e : ⁅(0 : 𝓛), h ⊗ₜ[k] y⁆ = 0 := zero_lie (L := 𝓛) (M := 𝓛) _
      exact ⟨by rw [e]; exact zero_mem _, by rw [map_zero, LinearMap.zero_apply]⟩
    | add u w _ _ hu hw =>
      have e : ⁅u + w, h ⊗ₜ[k] y⁆ = ⁅u, h ⊗ₜ[k] y⁆ + ⁅w, h ⊗ₜ[k] y⁆ :=
        add_lie (L := 𝓛) (M := 𝓛) _ _ _
      exact ⟨by rw [e]; exact add_mem hu.1 hw.1,
        by rw [map_add, LinearMap.add_apply, hu.2, hw.2, add_zero]⟩
    | smul r u _ hu =>
      have e : ⁅r • u, h ⊗ₜ[k] y⁆ = r • ⁅u, h ⊗ₜ[k] y⁆ := smul_lie (L := 𝓛) (M := 𝓛) _ _ _
      exact ⟨by rw [e]; exact Submodule.smul_mem _ r hu.1,
        by rw [map_smul, LinearMap.smul_apply, hu.2, smul_zero]⟩
  | add v w hv hw =>
    obtain ⟨m₁, l₁, h₁⟩ := hv
    obtain ⟨m₂, l₂, h₂⟩ := hw
    have a₁ : loopCongruence k g (max m₁ m₂) ≤ loopCongruence k g m₁ :=
      Submodule.span_mono fun _ ⟨f, a, hf, e⟩ => ⟨f, a, fun i hi => hf i (by omega), e⟩
    have a₂ : loopCongruence k g (max m₁ m₂) ≤ loopCongruence k g m₂ :=
      Submodule.span_mono fun _ ⟨f, a, hf, e⟩ => ⟨f, a, fun i hi => hf i (by omega), e⟩
    exact ⟨max m₁ m₂, le_max_of_le_left l₁, fun u hu =>
      ⟨by
        have e : ⁅u, v + w⁆ = ⁅u, v⁆ + ⁅u, w⁆ := lie_add (L := 𝓛) (M := 𝓛) _ _ _
        rw [e]; exact add_mem (h₁ u (a₁ hu)).1 (h₂ u (a₂ hu)).1,
        by rw [map_add, (h₁ u (a₁ hu)).2, (h₂ u (a₂ hu)).2, add_zero]⟩⟩

/-- `ι(u, 0)·ι(y) = ι(y)·ι(u, 0) + ι([u, y₀], 0)` in `U(ĝ)` when the cocycle vanishes on
`(u, y₀)`, `y₀` the loop part of `y`.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem ι_mul_ι_eq (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (u : 𝓛) (y : ofTwoCocycle 𝔠)
    (hc : (𝔠 : 𝓛 →ₗ[k] 𝓛 →ₗ[k] TrivialLieModule k 𝓛 k) u ((ofProd 𝔠).symm y).1 = 0) :
    (ιᵤ (ofProd 𝔠 (u, 0)) * ιᵤ y : UniversalEnvelopingAlgebra k (ofTwoCocycle 𝔠)) =
      ιᵤ y * ιᵤ (ofProd 𝔠 (u, 0)) + ιᵤ (ofProd 𝔠 (⁅u, ((ofProd 𝔠).symm y).1⁆, 0)) := by
  have hb : ⁅ofProd 𝔠 (u, 0), y⁆ = ofProd 𝔠 (⁅u, ((ofProd 𝔠).symm y).1⁆, 0) := by
    rw [bracket_ofTwoCocycle]
    simp only [Equiv.symm_apply_apply, hc, trivial_lie_zero, zero_add, sub_zero]
  have hι := (ιᵤ : ofTwoCocycle 𝔠 →ₗ⁅k⁆ UniversalEnvelopingAlgebra k (ofTwoCocycle 𝔠)).map_lie
    (ofProd 𝔠 (u, 0)) y
  rw [hb, Ring.lie_def] at hι
  rw [hι]; abel

/-- The generator case of `exists_mul_mem_of_loop`: for `y ∈ ĝ` and `n` some `m` has
`U⁰·(g ⊗ tᵐk[[t]])·ι(y) ⊆ U⁰·(g ⊗ tⁿk[[t]])` (the bracket and the cocycle are continuous).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem exists_mul_mem_of_gen (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (one : center k (ofTwoCocycle 𝔠)) (y : ofTwoCocycle 𝔠) (n : ℕ) :
    ∃ m : ℕ, ∀ j ∈ Submodule.span (NormalizedEnvelopingAlgebra k one)
        (NormalizedEnvelopingAlgebra.loop k one '' loopCongruence k g m),
      j * NormalizedEnvelopingAlgebra.mk k one (ιᵤ y) ∈
        Submodule.span (NormalizedEnvelopingAlgebra k one)
          (NormalizedEnvelopingAlgebra.loop k one '' loopCongruence k g n) := by
  obtain ⟨m, hnm, hm⟩ := exists_lie_cocycle_eq_zero k Φ hΦ hΦs ((ofProd 𝔠).symm y).1 n
  refine ⟨m, fun j hj => ?_⟩
  induction hj using Submodule.span_induction with
  | mem j hj =>
    obtain ⟨u, hu, rfl⟩ := hj
    have hmn : loopCongruence k g m ≤ loopCongruence k g n := Submodule.span_mono
      fun _ ⟨f, a, hf, e⟩ => ⟨f, a, fun i hi => hf i (by omega), e⟩
    have e : (NormalizedEnvelopingAlgebra.loop k one u *
        NormalizedEnvelopingAlgebra.mk k one (ιᵤ y) : NormalizedEnvelopingAlgebra k one) =
        NormalizedEnvelopingAlgebra.mk k one (ιᵤ y) * NormalizedEnvelopingAlgebra.loop k one u +
          NormalizedEnvelopingAlgebra.loop k one ⁅u, ((ofProd 𝔠).symm y).1⁆ := by
      change NormalizedEnvelopingAlgebra.mk k one (ιᵤ (ofProd 𝔠 (u, 0))) *
          NormalizedEnvelopingAlgebra.mk k one (ιᵤ y) =
        NormalizedEnvelopingAlgebra.mk k one (ιᵤ y) *
            NormalizedEnvelopingAlgebra.mk k one (ιᵤ (ofProd 𝔠 (u, 0))) +
          NormalizedEnvelopingAlgebra.mk k one (ιᵤ (ofProd 𝔠 (⁅u, ((ofProd 𝔠).symm y).1⁆, 0)))
      rw [← map_mul (NormalizedEnvelopingAlgebra.mk k one),
        ← map_mul (NormalizedEnvelopingAlgebra.mk k one),
        ← map_add (NormalizedEnvelopingAlgebra.mk k one), ι_mul_ι_eq k Φ hΦ hΦs u y (hm u hu).2]
    rw [e]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨u, hmn hu, rfl⟩))
      (Submodule.subset_span ⟨_, (hm u hu).1, rfl⟩)
  | zero => rw [zero_mul]; exact zero_mem _
  | add j j' _ _ hj hj' => rw [add_mul]; exact add_mem hj hj'
  | smul a j _ hj => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hj

/-- Right continuity of `U⁰` along `U⁰·(g ⊗ tⁿk[[t]])`: the products, sums and scalars of
right-continuous elements are right continuous, and the generators are
(`exists_mul_mem_of_gen`).
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
private theorem exists_mul_mem_of_loop (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g)
    (hΦs : Φ.IsSymm) (one : center k (ofTwoCocycle 𝔠))
    (b : NormalizedEnvelopingAlgebra k one) (n : ℕ) : ∃ m : ℕ,
      ∀ j ∈ Submodule.span (NormalizedEnvelopingAlgebra k one)
        (NormalizedEnvelopingAlgebra.loop k one '' loopCongruence k g m),
      j * b ∈ Submodule.span (NormalizedEnvelopingAlgebra k one)
        (NormalizedEnvelopingAlgebra.loop k one '' loopCongruence k g n) := by
  let I : ℕ → Submodule (NormalizedEnvelopingAlgebra k one) (NormalizedEnvelopingAlgebra k one) :=
    fun n => Submodule.span _ (NormalizedEnvelopingAlgebra.loop k one '' loopCongruence k g n)
  have hI {m n : ℕ} (h : n ≤ m) : I m ≤ I n :=
    Submodule.span_mono (Set.image_mono (show loopCongruence k g m ≤ loopCongruence k g n from
      Submodule.span_mono fun _ ⟨f, a, hf, e⟩ => ⟨f, a, fun i hi => hf i (by omega), e⟩))
  let P : NormalizedEnvelopingAlgebra k one → Prop :=
    fun b => ∀ n, ∃ m, ∀ j ∈ I m, j * b ∈ I n
  suffices hP : ∀ b, P b from hP b n
  have hgen (y : ofTwoCocycle 𝔠) : P (NormalizedEnvelopingAlgebra.mk k one (ιᵤ y)) :=
    exists_mul_mem_of_gen k Φ hΦ hΦs one y
  have hmul (a b : NormalizedEnvelopingAlgebra k one) (ha : P a) (hb : P b) : P (a * b) :=
    fun n => by
      obtain ⟨m₂, h₂⟩ := hb n
      obtain ⟨m₁, h₁⟩ := ha m₂
      exact ⟨m₁, fun j hj => by rw [← mul_assoc]; exact h₂ _ (h₁ j hj)⟩
  have hadd (a b : NormalizedEnvelopingAlgebra k one) (ha : P a) (hb : P b) : P (a + b) :=
    fun n => by
      obtain ⟨m₁, h₁⟩ := ha n
      obtain ⟨m₂, h₂⟩ := hb n
      exact ⟨max m₁ m₂, fun j hj => by
        rw [mul_add]
        exact add_mem (h₁ j (hI (le_max_left _ _) hj)) (h₂ j (hI (le_max_right _ _) hj))⟩
  have halg (r : k) : P (algebraMap k _ r) := fun n =>
    ⟨n, fun j hj => by rw [← Algebra.commutes, ← smul_eq_mul]; exact Submodule.smul_mem _ _ hj⟩
  intro b
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  change P (NormalizedEnvelopingAlgebra.mk k one b)
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom k _ t = b :=
    RingCon.mkₐ_surjective (α := k) (UniversalEnvelopingAlgebra.ringCon k _) b
  induction t using TensorAlgebra.induction with
  | algebraMap r => rw [AlgHom.commutes, AlgHom.commutes]; exact halg r
  | ι y =>
    have e : UniversalEnvelopingAlgebra.mkAlgHom k _ (TensorAlgebra.ι k y) =
      ιᵤ y := rfl
    rw [e]; exact hgen y
  | mul a b ha hb => rw [map_mul, map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add, map_add]; exact hadd _ _ ha hb

end Continuity

/-- `U⁰ = U(ĝ)/(1 - 1)` for `ĝ = 𝔤((t)) ⊕ k·1` with a Kac–Moody cocycle is right continuous along
`U⁰·(g ⊗ tⁿk[[t]])`: for `b ∈ U⁰` and `n` some `m` has `U⁰·(g ⊗ tᵐk[[t]])·b ⊆ U⁰·(g ⊗ tⁿk[[t]])`.
So `Ũ_κ(ĝ)` and `U'` are topological algebras.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
instance _root_.NormalizedEnvelopingAlgebra.instIsRightContinuousChainLoop
    (Φ : LinearMap.BilinForm k g) (hΦ : Φ.lieInvariant g) (hΦs : Φ.IsSymm)
    (one : center k (ofTwoCocycle (kacMoodyCocycle k g Φ hΦ hΦs))) :
    IsRightContinuousChain (loopIdeal k (NormalizedEnvelopingAlgebra.loop k one)) :=
  ⟨exists_mul_mem_of_loop k Φ hΦ hΦs one⟩

/-- The completion `Ũ_κ(ĝ) = lim_n U_κ(ĝ)/U_κ(ĝ)·(g ⊗ tⁿk[[t]])`, a topological `k`-algebra.
See more: Frenkel–Gaitsgory, Local geometric Langlands correspondence and affine Kac-Moody algebras,
§5.1, p. 48, unnumbered.
See more: Frenkel, Langlands correspondence for loop groups, §2.1.2, unnumbered.
Catalogue: rt-def-completed-universal-enveloping-algebra. -/
abbrev CompletedKacMoodyEnveloping (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g)
    (hκs : κ.IsSymm) : Type _ :=
  loopCompletion k (NormalizedEnvelopingAlgebra.loop k (kacMoodyCentral k κ hκ hκs))

variable (g) [FiniteDimensional k g]

set_option hygiene false in
local notation "𝓤" => NormalizedEnvelopingAlgebra k (KacMoodyExtension.one k g)

/-- `U⁰ = U(ĝ_c)/(1 - 1)` is right continuous along `I_n = U⁰·(g ⊗ 𝔪ⁿ)` (the Kac–Moody case
above at the critical form), so `U'` is a topological algebra.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.9.4, unnumbered.
Catalogue: rt-con-completed-twisted-universal-enveloping-algebra-u. -/
instance _root_.NormalizedEnvelopingAlgebra.instIsRightContinuousChainLoopCritical :
    IsRightContinuousChain (loopIdeal k (NormalizedEnvelopingAlgebra.loop k
      (KacMoodyExtension.one k g))) :=
  NormalizedEnvelopingAlgebra.instIsRightContinuousChainLoop k _ _ _ _

/-- `U' = lim_n U⁰/I_n`, `U⁰ = U(ĝ_c)/(1 - 1)` the twisted enveloping algebra of `g ⊗ K` (`c` the
critical form), `I_n = U⁰·(g ⊗ 𝔪ⁿ)`, `𝔪 = tk[[t]]`; a topological `k`-algebra.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.9.4, unnumbered.
Catalogue: rt-con-completed-twisted-universal-enveloping-algebra-u. -/
abbrev TwistedCompletedEnveloping : Type _ :=
  loopCompletion k (NormalizedEnvelopingAlgebra.loop k (KacMoodyExtension.one k g))

/-- `U'_i = lim_n U⁰_i/(I_n ∩ U⁰_i)`, the closure in `U'` of the PBW piece `U⁰_i = (k + ĝ_c)^i`:
the families of `U'` whose `n`-th term lies in the image of `U⁰_i`, a `k`-subspace of `U'`.
See more: Beilinson–Drinfeld, Quantization of Hitchin's integrable system and Hecke eigensheaves,
§2.9.4, unnumbered.
Catalogue: rt-con-completed-twisted-universal-enveloping-algebra-u. -/
def twistedEnvelopingFiltration (i : ℕ) : Submodule k (TwistedCompletedEnveloping k g) :=
  ⨅ n : ℕ, Submodule.comap (LinearMap.proj (R := k) n ∘ₗ
      ((Submodule.subtype _).restrictScalars k : TwistedCompletedEnveloping k g →ₗ[k] _))
    (Submodule.map ((Submodule.mkQ _).restrictScalars k) (((1 : Submodule k 𝓤) ⊔ LinearMap.range
      ((NormalizedEnvelopingAlgebra.mk k (KacMoodyExtension.one k g)).toLinearMap ∘ₗ
        (UniversalEnvelopingAlgebra.ι k (L := KacMoodyExtension k g)).toLinearMap)) ^ i))

end Level

/-- `gl̂_∞`: the `ℤ × ℤ` matrices `(a_ij)` with only finitely many nonzero diagonals,
with `[A, B] = AB - BA`, realised as the endomorphisms `A` of `k^(ℤ)` such that, for some `N`,
`a_ij = (A e_j)_i = 0` whenever `|i - j| > N`.
See more: Frenkel, Langlands correspondence for loop groups, §3.1.5, p. 69, prose.
Catalogue: rt-def-gl-∞-completed-full-version. -/
def glInfinityHat : LieSubalgebra k (Module.End k (ℤ →₀ k)) where
  carrier := {A | ∃ N : ℕ, ∀ i j : ℤ, (N : ℤ) < |i - j| → A (Finsupp.single j 1) i = 0}
  zero_mem' := ⟨0, fun _ _ _ => rfl⟩
  add_mem' := by
    rintro A B ⟨N, hA⟩ ⟨M, hB⟩
    refine ⟨max N M, fun i j h => ?_⟩
    rw [LinearMap.add_apply, Finsupp.add_apply,
      hA i j (lt_of_le_of_lt (by simp only [Nat.cast_le, le_max_left]) h),
      hB i j (lt_of_le_of_lt (by simp only [Nat.cast_le, le_max_right]) h), add_zero]
  smul_mem' := by
    rintro c A ⟨N, hA⟩
    exact ⟨N, fun i j h => by rw [LinearMap.smul_apply, Finsupp.smul_apply, hA i j h, smul_zero]⟩
  lie_mem' := by
    rintro A B ⟨N, hA⟩ ⟨M, hB⟩
    have key (A B : Module.End k (ℤ →₀ k)) (N M : ℕ)
        (hA : ∀ i j : ℤ, (N : ℤ) < |i - j| → A (Finsupp.single j 1) i = 0)
        (hB : ∀ i j : ℤ, (M : ℤ) < |i - j| → B (Finsupp.single j 1) i = 0) (i j : ℤ)
        (h : ((N + M : ℕ) : ℤ) < |i - j|) : (A * B) (Finsupp.single j 1) i = 0 := by
      rw [Module.End.mul_apply, ← Finsupp.sum_single (B (Finsupp.single j 1)), map_finsuppSum,
        Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finsupp.smul_single_one l (B (Finsupp.single j 1) l), map_smul, Finsupp.smul_apply,
        smul_eq_mul]
      by_cases hl : (M : ℤ) < |l - j|
      · rw [hB l j hl, zero_mul]
      · have := abs_sub_le i l j
        push_cast at h
        rw [hA i l (by linarith), mul_zero]
    refine ⟨N + M, fun i j h => ?_⟩
    rw [Ring.lie_def, LinearMap.sub_apply, Finsupp.sub_apply, key A B N M hA hB i j h,
      key B A M N hB hA i j (by rwa [Nat.add_comm]), sub_zero]

/-- The naive `gl_∞ = lim gl_n`: the `ℤ × ℤ` matrices `(a_ij)` with finitely many non-zero entries,
`[A, B] = AB - BA`, as the endomorphisms `A` of `k^(ℤ)` with `a_ij = (A e_j)_i` non-zero for
finitely many `(i, j)`.
See more: Frenkel, Langlands correspondence for loop groups, §3.1.5, p. 69, prose.
Catalogue: rt-def-gl-∞-completed-full-version. -/
def glInfinityFinitary : LieSubalgebra k (Module.End k (ℤ →₀ k)) where
  carrier := {A | {p : ℤ × ℤ | A (Finsupp.single p.2 1) p.1 ≠ 0}.Finite}
  zero_mem' := by
    simp only [Set.mem_ofPred_eq, LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply, ne_eq,
      not_true_eq_false, Set.ofPred_false, Set.finite_empty]
  add_mem' {A B} hA hB := (hA.union hB).subset fun p hp => by
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [LinearMap.add_apply, Finsupp.add_apply, h.1, h.2, add_zero])
  smul_mem' c A hA := hA.subset fun p hp h => hp (by
    rw [LinearMap.smul_apply, Finsupp.smul_apply, h, smul_zero])
  lie_mem' {A B} hA hB := by
    have key (A B : Module.End k (ℤ →₀ k))
        (hA : {p : ℤ × ℤ | A (Finsupp.single p.2 1) p.1 ≠ 0}.Finite)
        (hB : {p : ℤ × ℤ | B (Finsupp.single p.2 1) p.1 ≠ 0}.Finite) :
        {p : ℤ × ℤ | (A * B) (Finsupp.single p.2 1) p.1 ≠ 0}.Finite := by
      refine ((hA.image Prod.fst).prod (hB.image Prod.snd)).subset fun p hp => ?_
      by_contra hn
      refine hp ?_
      rw [Module.End.mul_apply, ← Finsupp.sum_single (B (Finsupp.single p.2 1)), map_finsuppSum,
        Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_eq_zero fun l hl => ?_
      rw [← Finsupp.smul_single_one l (B (Finsupp.single p.2 1) l), map_smul, Finsupp.smul_apply,
        smul_eq_mul]
      by_contra h0
      exact hn ⟨⟨(p.1, l), right_ne_zero_of_mul h0, rfl⟩,
        ⟨(l, p.2), Finsupp.mem_support_iff.mp hl, rfl⟩⟩
    refine ((key A B hA hB).union (key B A hB hA)).subset fun p hp => ?_
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    exact hp (by rw [Ring.lie_def, LinearMap.sub_apply, Finsupp.sub_apply, h.1, h.2, sub_zero])

/-- `J̄^a_n` for `n = -m - 1 < 0`: the linear function `φ ↦ Res_{t=0} ⟨φ(t), J^a⟩ tⁿ dt = φ_m(J^a)`
on `g*[[t]]` (formula (3.3-4)), for any `J^a ∈ g`.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.4, formula (3.3-4), p. 80-81.
Catalogue: rt-con-coordinate-functions-j-n-g-t-current-j. -/
def coordinateFunction (a : g) (m : ℕ) : HahnSeries ℕ (Module.Dual k g) →ₗ[k] k where
  toFun φ := φ.coeff m a
  map_add' φ ψ := by rw [HahnSeries.coeff_add, LinearMap.add_apply]
  map_smul' c φ := by rw [HahnSeries.coeff_smul, LinearMap.smul_apply, RingHom.id_apply]

/-- The generating series `J̄^a(z) = Σ_{n<0} J̄^a_n z^{-n-1}`, a power series in `z` over the
functions on `g*[[t]]`: its `z^m` coefficient is `J̄^a_{-m-1}`.
See more: Frenkel, Langlands correspondence for loop groups, §3.3.4, formula (3.3-4), p. 80-81.
Catalogue: rt-con-coordinate-functions-j-n-g-t-current-j. -/
def coordinateCurrent (a : g) : PowerSeries (HahnSeries ℕ (Module.Dual k g) → k) :=
  PowerSeries.mk fun m => coordinateFunction k a m

end LieAlgebra
