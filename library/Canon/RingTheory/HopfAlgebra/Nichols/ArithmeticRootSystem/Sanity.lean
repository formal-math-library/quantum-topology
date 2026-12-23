import Canon.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

open CategoryTheory TensorProduct

namespace HopfAlgebra

/-- Transmutation on a group algebra: with `R = g ⊗ u` for group elements, the braided product
twists `a` by conjugation with `g` and `b` by left translation with `u⁻¹`. -/
theorem braidedDualMul_single {k G : Type*} [CommRing k] [Group G] (g u x : G)
    (a b : Module.Dual k (MonoidAlgebra k G)) :
    braidedDualMul (MonoidAlgebra.single g (1 : k) ⊗ₜ[k] MonoidAlgebra.single u (1 : k)) a b
        (MonoidAlgebra.single x 1) =
      a (MonoidAlgebra.single (g⁻¹ * x * g) 1) * b (MonoidAlgebra.single (u⁻¹ * x) 1) := by
  simp [braidedDualMul, MonoidAlgebra.single_mul_single, Algebra.TensorProduct.tmul_mul_tmul]

/-- For `R = 1 ⊗ 1` the braided product is the convolution product `(a ⊗ b) ∘ Δ` of `H^*`. -/
theorem braidedDualMul_one_tmul_one {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H]
    (a b : Module.Dual k H) :
    braidedDualMul ((1 : H) ⊗ₜ[k] (1 : H)) a b =
      TensorProduct.lid k k ∘ₗ TensorProduct.map a b ∘ₗ Coalgebra.comul := by
  ext h
  simp [braidedDualMul, Algebra.TensorProduct.one_def]
  simp [← Algebra.TensorProduct.one_def]

/-- The coefficient of `y` in an element of `ℚ[G]`. -/
noncomputable def coeffAt {G : Type*} [Group G] (y : G) : Module.Dual ℚ (MonoidAlgebra ℚ G) :=
  Finsupp.lapply y ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℚ).toLinearMap

/-- On `ℚ[S₃]` with `R = (0 1) ⊗ 1` the braided product differs from the convolution product:
transmutation is not the identity. -/
theorem braidedDualMul_ne_convolution :
    braidedDualMul (MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : ℚ) ⊗ₜ[ℚ]
      MonoidAlgebra.single 1 1) ≠
    braidedDualMul (MonoidAlgebra.single 1 (1 : ℚ) ⊗ₜ[ℚ] MonoidAlgebra.single 1 1) := by
  intro h
  have e := congrArg (fun F => F (coeffAt ((Equiv.swap (0 : Fin 3) 1)⁻¹ * Equiv.swap 0 2 *
    Equiv.swap 0 1)) (coeffAt (Equiv.swap 0 2)) (MonoidAlgebra.single (Equiv.swap 0 2) 1)) h
  simp only [braidedDualMul_single, inv_one, one_mul, mul_one] at e
  simp [coeffAt, Finsupp.single_apply] at e
  exact absurd e (by decide)

end HopfAlgebra

namespace CartanScheme

variable {I A : Type*} [Fintype I] [DecidableEq I] (C : CartanScheme I A)

/-- `σᵢᵃ(αᵢ) = -αᵢ`. -/
theorem reflection_single_self (i : I) (a : A) :
    C.reflection i a (Pi.single i 1) = -Pi.single i 1 := by
  ext j
  by_cases h : j = i <;> simp [Pi.single_apply, (C.cartan_isGeneralizedCartan a).diag, h]

/-- `σᵢᵃ(αⱼ) = αⱼ - cᵃᵢⱼ αᵢ`: the row `i` of `Cᵃ`, not the column, enters. -/
theorem reflection_single (i j : I) (a : A) :
    C.reflection i a (Pi.single j 1) = Pi.single j 1 - C.cartan a i j • Pi.single i 1 := by
  ext l
  simp [Pi.single_apply]

/-- The generator `σᵢᵃ` is an arrow `a → rᵢ(a)` of the Weyl groupoid. -/
theorem reflection_mem_weylGroupoid (i : I) (a : A) :
    C.reflection i a ∈ C.weylGroupoid.arrows (a : AutGroupoid I A) (C.r i a) :=
  (Subgroupoid.le_iff _ _).1 le_sup_left (Subgroupoid.subset_generated _ _ _ ⟨i, rfl, rfl⟩)

/-- `σᵢ^{rᵢ(a)} σᵢᵃ = id`: the generators at `a` and `rᵢ(a)` are mutually inverse. -/
theorem reflection_r_reflection (i : I) (a : A) (v : I → ℤ) :
    C.reflection i (C.r i a) (C.reflection i a v) = v := by
  have h : C.reflection i (C.r i a) = C.reflection i a := by
    ext v j
    simp [C.cartan_r]
  rw [h]
  exact (C.reflection i a).apply_symm_apply v

/-- The identities and the generated arrows both lie in the Weyl groupoid. -/
theorem discrete_le_weylGroupoid : Subgroupoid.discrete ≤ C.weylGroupoid := le_sup_right

/-- Every object of the scheme is an object of the Weyl groupoid, in every rank (rank zero
included). -/
theorem weylGroupoid_objs_eq_univ : C.weylGroupoid.objs = Set.univ :=
  Set.eq_univ_of_forall fun a => ⟨𝟙 (a : AutGroupoid I A),
    (Subgroupoid.le_iff _ _).1 C.discrete_le_weylGroupoid (Subgroupoid.Discrete.Arrows.id _)⟩

/-- In rank zero the Weyl groupoid is discrete: its arrows are the identities of the objects. -/
theorem weylGroupoid_eq_discrete [IsEmpty I] : C.weylGroupoid = Subgroupoid.discrete := by
  refine le_antisymm (sup_le ?_ le_rfl) C.discrete_le_weylGroupoid
  refine sInf_le ?_
  intro c d f hf
  exact isEmptyElim hf.choose

/-- If every `rᵢ` is the identity, there are no arrows between distinct objects: the Weyl groupoid
is not all of `AutGroupoid I A`. -/
theorem weylGroupoid_arrows_eq_empty (hr : ∀ i, C.r i = id) {a b : A} (hab : a ≠ b) :
    C.weylGroupoid.arrows (a : AutGroupoid I A) b = ∅ := by
  have hle : C.weylGroupoid ≤ (⊤ : Subgroupoid (AutGroupoid I A)).disconnect := by
    refine sup_le ?_ ?_
    · refine sInf_le ?_
      intro c d f hf
      obtain ⟨i, hi, -⟩ := hf
      refine ⟨?_, Subgroupoid.mem_top _⟩
      rw [← hi, hr i]
      rfl
    · rw [Subgroupoid.le_iff]
      rintro _ _ _ ⟨⟩
      exact ⟨rfl, Subgroupoid.mem_top _⟩
  exact Set.eq_empty_of_forall_notMem fun f hf =>
    hab ((Subgroupoid.le_iff _ _).1 hle hf).1

end CartanScheme

namespace Matrix

variable {k I : Type*} [Field k]

/-- `χ(αᵢ, αⱼ) = qᵢⱼ`: the bicharacter on simple roots is `q`, not its transpose. -/
theorem bicharacter_single [Fintype I] [DecidableEq I] (q : Matrix I I kˣ) (i j : I) :
    q.bicharacter (Pi.single i 1) (Pi.single j 1) = q i j := by
  simp [Matrix.bicharacter, Pi.single_apply]

/-- `m = 0` satisfies Heckenberger's condition iff `qᵢⱼ qⱼᵢ = 1`, so `cᵢⱼ = 0` exactly then. -/
theorem isCartanRoot_zero_iff (q : Matrix I I kˣ) (i j : I) :
    q.IsCartanRoot i j 0 ↔ q i j * q j i = 1 := by
  simp only [Matrix.IsCartanRoot]
  simp [sub_eq_zero]
  rw [← Units.val_mul, Units.val_eq_one]

/-- If `qᵢᵢ = -1` then `m = 1` satisfies Heckenberger's condition through the factor
`(2)_{qᵢᵢ} = 1 + qᵢᵢ = 0`, whatever `qᵢⱼ qⱼᵢ` is. -/
theorem isCartanRoot_one_of_eq_neg_one (q : Matrix I I kˣ) (i j : I)
    (h : (q i i : k) = -1) : q.IsCartanRoot i j 1 := by
  simp [Matrix.IsCartanRoot, h]

end Matrix

namespace ArithmeticRootSystem

/-- In rank zero there are no roots. -/
theorem roots_eq_empty_of_isEmpty {k I A : Type*} [Field k] [Fintype I] [DecidableEq I]
    [IsEmpty I] (S : ArithmeticRootSystem k I A) (a : A) : S.roots a = ∅ := by
  ext α
  have hα : α = 0 := funext fun i => isEmptyElim i
  subst hα
  simpa using S.zero_notMem a

/-- The reflection of the rank-one Cartan scheme `(2)` is `v ↦ -v`. -/
theorem rankOne_reflection (C : CartanScheme Unit Unit) (v : Unit → ℤ) :
    C.reflection () () v = -v := by
  ext u
  cases u
  simp [(C.cartan_isGeneralizedCartan ()).diag]
  ring

/-- The rank-one Cartan scheme: one object, `r = id`, Cartan matrix `(2)`. -/
def rankOneScheme : CartanScheme Unit Unit where
  r _ := id
  cartan _ := Matrix.of fun _ _ => 2
  nonempty := ⟨()⟩
  r_involutive _ _ := rfl
  cartan_isGeneralizedCartan _ :=
    ⟨fun _ => rfl, fun i j h => (h (Subsingleton.elim i j)).elim, fun _ _ => Iff.rfl⟩
  cartan_r _ _ _ := rfl

/-- Every braiding `(q)` of rank one has the arithmetic root system `{±α}` (the quantum line). -/
theorem exists_rankOne {k : Type*} [Field k] (q : kˣ) :
    ∃ S : ArithmeticRootSystem k Unit Unit, S.bichar () = Matrix.of (fun _ _ => q) ∧
      S.roots () = {Pi.single () 1, -Pi.single () 1} := by
  have hσ := rankOne_reflection rankOneScheme
  refine ⟨{ rankOneScheme with
    bichar := fun _ => Matrix.of fun _ _ => q
    roots := fun _ => {Pi.single () 1, -Pi.single () 1}
    finite_roots := fun _ => Set.toFinite _
    zero_notMem := fun _ h => ?_
    nonneg_or_nonpos := fun _ α h => ?_
    neg_mem := fun _ α h => ?_
    smul_single_mem_iff := fun _ i n => ?_
    image_reflection := fun a i => ?_
    iterate_r_r := fun _ i j h => (h (Subsingleton.elim i j)).elim
    cartan_isCartanRoot := fun _ i j h => (h (Subsingleton.elim i j)).elim
    cartan_minimal := fun _ i j h => (h (Subsingleton.elim i j)).elim
    bichar_r := fun a i j l => ?_ }, rfl, rfl⟩
  · rcases h with h | h <;> simpa using congrFun h ()
  · rcases h with rfl | rfl
    · exact Or.inl fun u => by simp
    · exact Or.inr fun u => by simp
  · rcases h with rfl | rfl <;> simp
  · cases i
    simp [funext_iff]
  · cases a; cases i
    simp only [Set.image_pair, hσ, neg_neg]
    exact Set.pair_comm _ _
  · cases a; cases i
    simp [Matrix.bicharacter, hσ, -CartanScheme.reflection_apply]

end ArithmeticRootSystem

namespace ArithmeticRootSystem

/-- The Cartan matrix of type `A₂`, `!![2, -1; -1, 2]`, on `Fin 2`. -/
def a2Cartan : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j => if i = j then 2 else -1

/-- `A₂` is a generalized Cartan matrix. -/
theorem a2Cartan_isGeneralizedCartan : a2Cartan.IsGeneralizedCartan where
  diag := by decide +kernel
  nonpos := by simp only [Fin.forall_fin_two]; decide +kernel
  eq_zero_iff := by simp only [Fin.forall_fin_two]; decide +kernel

/-- The standard Cartan scheme of type `A₂` on the two objects `false ≠ true`: both reflections
`r₁, r₂` swap the objects and both objects carry the matrix `A₂` (Cuntz–Heckenberger's standard
scheme of a Cartan matrix, doubled). -/
def a2Scheme : CartanScheme (Fin 2) Bool where
  r _ := not
  cartan _ := a2Cartan
  nonempty := ⟨true⟩
  r_involutive _ := Bool.not_not
  cartan_isGeneralizedCartan _ := a2Cartan_isGeneralizedCartan
  cartan_r _ _ _ := rfl

/-- The Cartan matrix of `a2Scheme` is not diagonal, `c₁₂ = -1 ≠ 0`. -/
theorem a2Scheme_cartan_zero_one : a2Scheme.cartan true 0 1 = -1 := by decide +kernel

/-- Every reflection moves every object; the scheme has two objects connected by `rᵢ`. -/
theorem a2Scheme_r_ne : ∀ (i : Fin 2) (a : Bool), a2Scheme.r i a ≠ a := by decide +kernel

/-- The simple root `α₁ = (1, 0)`. -/
def α₁ : Fin 2 → ℤ := Pi.single 0 1

/-- The simple root `α₂ = (0, 1)`. -/
def α₂ : Fin 2 → ℤ := Pi.single 1 1

/-- The six roots of `A₂`: `{±α₁, ±α₂, ±(α₁ + α₂)}`. -/
def a2Roots : Finset (Fin 2 → ℤ) := {α₁, α₂, α₁ + α₂, -α₁, -α₂, -(α₁ + α₂)}

/-- `A₂` has six roots. -/
theorem card_a2Roots : a2Roots.card = 6 := by decide +kernel

/-- `α₁ + α₂` is a root. -/
theorem add_mem_a2Roots : α₁ + α₂ ∈ a2Roots := by decide +kernel

/-- `0` is not a root. -/
theorem zero_notMem_a2Roots : (0 : Fin 2 → ℤ) ∉ a2Roots := by decide +kernel

/-- Every root is positive or negative, coordinatewise. -/
theorem a2Roots_sign : ∀ α ∈ a2Roots, (∀ i, 0 ≤ α i) ∨ (∀ i, α i ≤ 0) := by decide +kernel

/-- `R = -R`. -/
theorem a2Roots_neg : ∀ α ∈ a2Roots, -α ∈ a2Roots := by decide +kernel

/-- Every coordinate of a root of `A₂` is `-1`, `0` or `1`. -/
theorem a2Roots_entry : ∀ α ∈ a2Roots, ∀ i, α i = -1 ∨ α i = 0 ∨ α i = 1 := by decide +kernel

/-- `±αᵢ ∈ R`, written with the scalars `1` and `-1` as in R2. -/
theorem single_mem_a2Roots :
    ∀ i : Fin 2, (1 : ℤ) • Pi.single i 1 ∈ a2Roots ∧ (-1 : ℤ) • Pi.single i 1 ∈ a2Roots := by
  decide +kernel

/-- `0 • αᵢ ∉ R`. -/
theorem zero_smul_notMem_a2Roots : ∀ i : Fin 2, (0 : ℤ) • Pi.single i 1 ∉ a2Roots := by
  decide +kernel

/-- The reflections of `a2Scheme` map `R` into `R`. -/
theorem reflection_mem_a2Roots :
    ∀ (i : Fin 2) (a : Bool), ∀ α ∈ a2Roots, a2Scheme.reflection i a α ∈ a2Roots := by
  decide +kernel

/-- The reflections of `a2Scheme` map `R` onto `R`. -/
theorem reflection_surj_a2Roots :
    ∀ (i : Fin 2) (a : Bool), ∀ α ∈ a2Roots, ∃ β ∈ a2Roots, a2Scheme.reflection i a β = α := by
  decide +kernel

/-- `11` is prime, so `ZMod 11 = 𝔽₁₁` is a field. -/
instance factPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- `q = 3 ∈ 𝔽₁₁`, a primitive fifth root of unity (`3⁵ = 243 = 1 + 22 · 11`), as a unit with
inverse `4`. -/
def q11 : (ZMod 11)ˣ := Units.mkOfMulEqOne 3 4 (by decide)

/-- `q` has order `5`, odd and `> 1` as EGNO require. -/
theorem q11_pow_five : q11 ^ 5 = 1 ∧ q11 ≠ 1 := by decide +kernel

/-- EGNO's braiding `χ(αᵢ, αⱼ) = q^{aᵢⱼ}` for `A₂`: `qᵢᵢ = q² = 9`, `qᵢⱼ = q⁻¹ = 4` (`i ≠ j`). -/
def a2Bichar : Matrix (Fin 2) (Fin 2) (ZMod 11)ˣ :=
  Matrix.of fun i j => if i = j then q11 ^ 2 else q11⁻¹

/-- `qᵢⱼ = q^{aᵢⱼ}` entry by entry. -/
theorem a2Bichar_eq_zpow : ∀ i j : Fin 2, a2Bichar i j = q11 ^ a2Cartan i j := by
  simp only [Fin.forall_fin_two]; decide +kernel

/-- Heckenberger's condition holds at `m = -aᵢⱼ = 1`: `(1 + q²)(q² · q⁻¹ · q⁻¹ - 1) = 0`. -/
theorem a2_isCartanRoot :
    ∀ i j : Fin 2, i ≠ j → a2Bichar.IsCartanRoot i j (a2Cartan i j).natAbs := by
  unfold Matrix.IsCartanRoot
  decide +kernel

/-- Heckenberger's condition fails at `m = 0`: `qᵢⱼ qⱼᵢ = q⁻² = 5 ≠ 1`. -/
theorem a2_cartan_minimal :
    ∀ i j : Fin 2, i ≠ j → ∀ m < (a2Cartan i j).natAbs, ¬ a2Bichar.IsCartanRoot i j m := by
  unfold Matrix.IsCartanRoot
  decide +kernel

/-- The braiding is reflection-invariant: `χ(σᵢ αⱼ, σᵢ αₗ) = χ(αⱼ, αₗ)`, since `χ = q^{(·,·)}` for
the `W`-invariant symmetric form of `A₂`. -/
theorem a2_bichar_reflection :
    ∀ (a : Bool) (i j l : Fin 2), a2Bichar j l = a2Bichar.bicharacter
      (a2Scheme.reflection i a (Pi.single j 1)) (a2Scheme.reflection i a (Pi.single l 1)) := by
  simp only [Bool.forall_bool, Fin.forall_fin_two]; decide +kernel

/-- The arithmetic root system of type `A₂` over `𝔽₁₁` with `q = 3`: EGNO Example 8.25.16 for the
Cartan matrix `A₂` and a primitive fifth root of unity, on the two-object scheme `a2Scheme`, with
`Rᵃ = {±α₁, ±α₂, ±(α₁ + α₂)}` and `χᵃ(αᵢ, αⱼ) = q^{aᵢⱼ}` at both objects. -/
def a2System : ArithmeticRootSystem (ZMod 11) (Fin 2) Bool where
  toCartanScheme := a2Scheme
  bichar _ := a2Bichar
  roots _ := (a2Roots : Set (Fin 2 → ℤ))
  finite_roots _ := a2Roots.finite_toSet
  zero_notMem _ h := zero_notMem_a2Roots (Finset.mem_coe.1 h)
  nonneg_or_nonpos _ α hα :=
    (a2Roots_sign α (Finset.mem_coe.1 hα)).imp (fun h i => h i) (fun h i => h i)
  neg_mem _ α hα := Finset.mem_coe.2 (a2Roots_neg α (Finset.mem_coe.1 hα))
  smul_single_mem_iff _ i n := by
    constructor
    · intro h
      have hn := a2Roots_entry _ (Finset.mem_coe.1 h) i
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at hn
      rcases hn with rfl | rfl | rfl
      · exact Or.inr rfl
      · exact absurd (Finset.mem_coe.1 h) (zero_smul_notMem_a2Roots i)
      · exact Or.inl rfl
    · rintro (rfl | rfl)
      · exact Finset.mem_coe.2 (single_mem_a2Roots i).1
      · exact Finset.mem_coe.2 (single_mem_a2Roots i).2
  image_reflection a i := by
    apply Set.Subset.antisymm
    · rintro _ ⟨β, hβ, rfl⟩
      exact Finset.mem_coe.2 (reflection_mem_a2Roots i a β (Finset.mem_coe.1 hβ))
    · intro β hβ
      obtain ⟨γ, hγ, hγβ⟩ := reflection_surj_a2Roots i a β (Finset.mem_coe.1 hβ)
      exact ⟨γ, Finset.mem_coe.2 hγ, hγβ⟩
  iterate_r_r a i j _ := by
    have h : a2Scheme.r i ∘ a2Scheme.r j = id := funext fun b => Bool.not_not b
    simp only [h, Function.iterate_id, id_eq]
  cartan_isCartanRoot _ i j hij := a2_isCartanRoot i j hij
  cartan_minimal _ i j hij := a2_cartan_minimal i j hij
  bichar_r a i j l := a2_bichar_reflection a i j l

/-- The root system has six roots at each object. -/
theorem a2System_roots_ncard (a : Bool) : (a2System.roots a).ncard = 6 := by
  rw [show a2System.roots a = (a2Roots : Set (Fin 2 → ℤ)) from rfl, Set.ncard_coe_finset,
    card_a2Roots]

end ArithmeticRootSystem

namespace ComplementaryLemmas

variable {k A : Type*} [Field k]

/-- Finitely many roots exclude the affine root systems: no arithmetic root system has the Cartan
matrix of `A₁⁽¹⁾` at all its objects. The roots `(n + 1) α₁ + n α₂` would lie in every root set. -/
theorem exists_cartan_ne_affine (S : ArithmeticRootSystem k (Fin 2) A) :
    ∃ a, S.cartan a ≠ !![2, -2; -2, 2] := by
  by_contra! h
  have key (n : ℕ) : ∀ a, (![n + 1, n] : Fin 2 → ℤ) ∈ S.roots a ∧
      (![n, n + 1] : Fin 2 → ℤ) ∈ S.roots a := by
    induction n with
    | zero =>
      refine fun a => ⟨?_, ?_⟩
      · convert (S.smul_single_mem_iff a 0 1).2 (Or.inl rfl) using 1
        ext i; fin_cases i <;> simp
      · convert (S.smul_single_mem_iff a 1 1).2 (Or.inl rfl) using 1
        ext i; fin_cases i <;> simp
    | succ n ih =>
      refine fun a => ⟨?_, ?_⟩
      · have h0 := (S.image_reflection (S.r 0 a) 0).subset ⟨_, (ih _).2, rfl⟩
        rw [S.r_involutive 0 a] at h0
        convert h0 using 1
        ext i; fin_cases i <;> simp [h]; ring
      · have h1 := (S.image_reflection (S.r 1 a) 1).subset ⟨_, (ih _).1, rfl⟩
        rw [S.r_involutive 1 a] at h1
        convert h1 using 1
        ext i; fin_cases i <;> simp [h]; ring
  obtain ⟨a⟩ := S.nonempty
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (![n + 1, n] : Fin 2 → ℤ)) ?_
    (fun n => (key n a).1) (S.finite_roots a)
  intro m n hmn
  simpa using congrFun hmn 1

open ArithmeticRootSystem

/-- The Cartan scheme of `𝔰𝔩(2|1)`: three objects `0`, `1`, `2`, of which `r₁` exchanges the first
two and `r₂` the last two, with the Cartan matrix `A₂` at each. -/
def superScheme : CartanScheme (Fin 2) (Fin 3) where
  r := ![![1, 0, 2], ![0, 2, 1]]
  cartan _ := a2Cartan
  nonempty := ⟨0⟩
  r_involutive := by unfold Function.Involutive; decide
  cartan_isGeneralizedCartan _ := a2Cartan_isGeneralizedCartan
  cartan_r _ _ _ := rfl

/-- The braidings of `superScheme`: `q₁₁ = -1`, `q₂₂ = q²`, `q₁₂ = q₂₁ = q⁻¹` at the object `0`, and
its two reflections, for `q = 3 ∈ 𝔽₁₁`. -/
def superBraiding : Fin 3 → Matrix (Fin 2) (Fin 2) (ZMod 11)ˣ :=
  ![!![-1, q11⁻¹; q11⁻¹, q11 ^ 2], !![-1, -q11; -q11, -1], !![q11 ^ 2, q11⁻¹; q11⁻¹, -1]]

/-- The positive roots of `A₂` are `α₁`, `α₂`, `α₁ + α₂`. -/
theorem ncard_a2Roots_inter_cone {i j : Fin 2} (hij : i ≠ j) : ((a2Roots : Set (Fin 2 → ℤ)) ∩
    {α | ∃ m n : ℕ, α = (m : ℤ) • Pi.single i 1 + (n : ℤ) • Pi.single j 1}).ncard = 3 := by
  have h : (a2Roots : Set (Fin 2 → ℤ)) ∩
      {α | ∃ m n : ℕ, α = (m : ℤ) • Pi.single i 1 + (n : ℤ) • Pi.single j 1} =
        ↑(a2Roots.filter fun α => ∀ l, 0 ≤ α l) := by
    ext α
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_ofPred_eq, Finset.coe_filter]
    refine and_congr_right fun _ => ⟨?_, fun h => ⟨(α i).toNat, (α j).toNat, ?_⟩⟩
    · rintro ⟨m, n, rfl⟩ l
      fin_cases l <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢
    · rw [Int.toNat_of_nonneg (h i), Int.toNat_of_nonneg (h j)]
      ext l
      fin_cases l <;> fin_cases i <;> fin_cases j <;> simp at hij ⊢
  rw [h, Set.ncard_coe_finset]
  decide +kernel

/-- The arithmetic root system of `𝔰𝔩(2|1)` over `𝔽₁₁` with `q = 3`: the braiding changes from
object to object, and `(r₁r₂)³ = id` although `(r₁r₂)²` is not the identity. -/
def superSystem : ArithmeticRootSystem (ZMod 11) (Fin 2) (Fin 3) where
  toCartanScheme := superScheme
  bichar := superBraiding
  roots _ := (a2Roots : Set (Fin 2 → ℤ))
  finite_roots _ := a2System.finite_roots false
  zero_notMem _ := a2System.zero_notMem false
  nonneg_or_nonpos _ := a2System.nonneg_or_nonpos false
  neg_mem _ := a2System.neg_mem false
  smul_single_mem_iff _ := a2System.smul_single_mem_iff false
  image_reflection _ i := a2System.image_reflection false i
  iterate_r_r a i j hij := by
    rw [ncard_a2Roots_inter_cone hij]
    revert a i j
    decide
  cartan_isCartanRoot := by
    unfold Matrix.IsCartanRoot
    decide +kernel
  cartan_minimal := by
    unfold Matrix.IsCartanRoot
    decide +kernel
  bichar_r a := by
    fin_cases a <;> simp only [Fin.forall_fin_two] <;> decide +kernel

end ComplementaryLemmas
