import Canon.RepresentationTheory.Categorification.Stendhal.ParabolicO
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Multilinear.Basis

universe u

open CategoryTheory TensorProduct
open scoped ModuleCat

attribute [local instance 100] LieRing.ofAssociativeRing

namespace Pyramid

/-- For `π = (2,1,2)`, `λ_1 = 1`, `λ_2 = 2`, `λ_3 = 0` (`λ_j = #{i | π_i = j}`).
Catalogue: qt-def-parabolic-subalgebra-and-weight-attached-to-a-composition. -/
theorem weight_two_one_two :
    weight [2, 1, 2] 1 = 1 ∧ weight [2, 1, 2] 2 = 2 ∧ weight [2, 1, 2] 3 = 0 := by
  simp +decide

/-- Degenerate: a part `0` contributes `ω_0 = 0`, and the empty composition has `λ = 0`.
Catalogue: qt-def-parabolic-subalgebra-and-weight-attached-to-a-composition. -/
theorem weight_zero_parts : weight [0] = 0 ∧ weight [] = 0 := by
  simp [weight]

/-- The ground state of `(2)` is `(2,1)`, of `(1,1)` is `(1,1)`.
Catalogue: qt-con-the-induced-module-p-d. -/
theorem groundState_examples : groundState [2] 0 = 2 ∧ groundState [2] 1 = 1 ∧
    groundState [1, 1] 0 = 1 ∧ groundState [1, 1] 1 = 1 := by
  decide

end Pyramid

namespace UniversalEnvelopingAlgebra

variable (K : Type u) [Field K]

local notation "𝒰" N => UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)

/-- Corrected oracle: for `π = (1,…,1)` (`𝔭 = 𝔟`), `O^p` is BGG category `O`.
Catalogue: qt-def-parabolic-category-o. -/
theorem glParabolicCategoryO_borel (N : ℕ) :
    glParabolicCategoryO K N (List.replicate N 1) =
      categoryO (glCartan K N) (glParabolic K N (List.replicate N 1)) := by
  funext M
  exact propext ⟨And.left, fun h => ⟨h, h.2.2⟩⟩

/-- Structural lemma: for `π = (N)`, `𝔭 = gl_N`.
Catalogue: qt-def-parabolic-category-o. -/
theorem mem_glParabolic_single (N : ℕ) (x : Matrix (Fin N) (Fin N) K) :
    x ∈ glParabolic K N [N] := by
  have hc : ∀ k : Fin N, Pyramid.columnOf [N] k = 0 := fun k => by
    simp [Pyramid.columnOf, Pyramid.colStart, Nat.not_le.mpr k.isLt]
  change Matrix.BlockTriangular _ _
  intro i j h
  simp [hc] at h

/-- For `π = (N)` (`𝔭 = gl_N`), `O^p` is the modules of `O` that are locally
finite for all of `gl_N` (not all of `O`).
Catalogue: qt-def-parabolic-category-o. -/
theorem glParabolicCategoryO_top_iff (N : ℕ) (M : ModuleCat.{u} (𝒰 N)) :
    glParabolicCategoryO K N [N] M ↔
      categoryO (glCartan K N) (glParabolic K N (List.replicate N 1)) M ∧
        IsLocallyFinite M (⊤ : LieSubalgebra K (Matrix (Fin N) (Fin N) K)) := by
  refine ⟨fun h => ⟨h.1, fun m => ?_⟩, fun h => ⟨h.1, fun m => ?_⟩⟩
  · obtain ⟨V, hm, hV, hst⟩ := h.2 m
    exact ⟨V, hm, hV, fun x _ v hv => hst x (mem_glParabolic_single K N x) v hv⟩
  · obtain ⟨V, hm, hV, hst⟩ := h.2 m
    exact ⟨V, hm, hV, fun x _ v hv => hst x (LieSubalgebra.mem_top x) v hv⟩

/-- Structural lemma: in `A ⧸ I`, `I ≤ J` a proper left ideal, the classes of `J` lie in the sum
of the proper submodules.
Catalogue: qt-def-parabolic-verma-module. -/
theorem mk_mem_supProper {A : Type*} [Ring A] (I J : Submodule A A) (hIJ : I ≤ J)
    (h1 : (1 : A) ∉ J) (a : A) (ha : a ∈ J) :
    (Submodule.Quotient.mk a : A ⧸ I) ∈ Submodule.supProper A (A ⧸ I) := by
  refine le_sSup (s := {S : Submodule A (A ⧸ I) | S ≠ ⊤}) (a := J.map I.mkQ) ?_
    (Submodule.mem_map_of_mem ha)
  intro hS
  obtain ⟨v, hv, he⟩ := (Submodule.mem_map).mp (hS ▸ Submodule.mem_top :
    (Submodule.Quotient.mk 1 : A ⧸ I) ∈ J.map I.mkQ)
  have h := hIJ ((Submodule.Quotient.eq I).mp he)
  exact h1 (by simpa using J.sub_mem hv h)

/-- `L(0,-1,…,-N+1)` is the trivial module: `gl_N` kills its highest weight vector.
Catalogue: qt-def-parabolic-verma-module. -/
theorem glSimpleModule_trivial (N : ℕ) (x : Matrix (Fin N) (Fin N) K) :
    ι K x • (Submodule.Quotient.mk (Submodule.Quotient.mk 1 : glVermaModule K N fun i => -(i : ℤ)) :
      glSimpleModule K N fun i => -(i : ℤ)) = 0 := by
  have hl : glWeight K N (fun i => -(i : ℤ)) = 0 := by simp [glWeight]
  have hχ : ∀ h, extendCharacter (glCartan K N) (glParabolic K N (List.replicate N 1)) h
      (glWeight K N fun i => -(i : ℤ)) = 0 := fun h => by
    rw [hl]
    unfold extendCharacter
    split_ifs with h
    · exact h.unique h.exists.choose_spec fun _ => by simp
    · rfl
  refine (Submodule.Quotient.mk_smul _ (ι K x) _).symm.trans
    ((Submodule.Quotient.mk_eq_zero _).mpr ?_)
  have e : ι K x • (Submodule.Quotient.mk 1 : glVermaModule K N fun i => -(i : ℤ)) =
      Submodule.Quotient.mk (ι K x) :=
    (Submodule.Quotient.mk_smul _ (ι K x) (1 : 𝒰 N)).symm.trans
      (congrArg Submodule.Quotient.mk (mul_one (ι K x)))
  refine e ▸ mk_mem_supProper _ (RingHom.ker (counitAlgHom K (Matrix (Fin N) (Fin N) K))) ?_
    (by simp [RingHom.mem_ker]) _ (by simp [RingHom.mem_ker, counitAlgHom])
  rw [Submodule.span_le]
  rintro _ ⟨y, rfl⟩
  simp [RingHom.mem_ker, counitAlgHom]
  exact (congrArg (fun χ : LieAlgebra.LieCharacter K (glParabolic K N (List.replicate N 1)) =>
    χ y) (hχ _)).trans rfl

/-- Structural lemma: for `N = 1` every matrix lies in the diagonal Cartan. 
Catalogue: qt-def-parabolic-verma-module. -/
theorem mem_glCartan_one (x : Matrix (Fin 1) (Fin 1) K) : x ∈ glCartan K 1 := by
  refine ⟨mem_glParabolic_single K 1 x, ?_⟩
  change Matrix.BlockTriangular _ _
  intro i j h
  exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)

/-- Structural lemma: for `N = 1` the character of `M(a)` is `x ↦ a_0 x_00`. 
Catalogue: qt-def-parabolic-verma-module. -/
theorem extendCharacter_one (a : ℕ → ℤ) (x : glParabolic K 1 (List.replicate 1 1)) :
    extendCharacter (glCartan K 1) (glParabolic K 1 (List.replicate 1 1)) inf_le_left
      (glWeight K 1 a) x = (a 0 : K) * (x : Matrix (Fin 1) (Fin 1) K) 0 0 := by
  let χ : LieAlgebra.LieCharacter K (glParabolic K 1 (List.replicate 1 1)) :=
    { toFun := fun y => (a 0 : K) * (y : Matrix (Fin 1) (Fin 1) K) 0 0
      map_add' := fun y z => by
        change (a 0 : K) * ((y : Matrix (Fin 1) (Fin 1) K) + z) 0 0 = _
        rw [Matrix.add_apply, mul_add]
      map_smul' := fun c y => by
        change (a 0 : K) * (c • (y : Matrix (Fin 1) (Fin 1) K)) 0 0 = _
        rw [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm]
      map_lie' := fun {y z} => by
        change (a 0 : K) * ((y : Matrix (Fin 1) (Fin 1) K) * z - z * y) 0 0 = _
        simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
        ring }
  have hl : ∀ y : glCartan K 1,
      glWeight K 1 a y = (a 0 : K) * (y : Matrix (Fin 1) (Fin 1) K) 0 0 := fun y => by
    simp [glWeight]
  have hχ : ∀ y : glCartan K 1, χ ⟨y, inf_le_left (a := glParabolic K 1 (List.replicate 1 1))
      y.2⟩ = glWeight K 1 a y := fun y => (hl y).symm
  have h : ∃! χ' : LieAlgebra.LieCharacter K (glParabolic K 1 (List.replicate 1 1)),
      ∀ y : glCartan K 1, χ' ⟨y, inf_le_left (a := glParabolic K 1 (List.replicate 1 1)) y.2⟩ =
        glWeight K 1 a y :=
    ⟨χ, hχ, fun χ' hχ' => LieHom.ext fun y =>
      (hχ' ⟨y, mem_glCartan_one K y⟩).trans (hl _)⟩
  unfold extendCharacter
  rw [dif_pos h, h.unique h.exists.choose_spec hχ]
  rfl

/-- Structural lemma: for `N = 1`, `M(a)` is spanned over `K` by its nonzero generator, on
which `e_11` acts by `a_0`. 
Catalogue: qt-def-parabolic-verma-module. -/
theorem glVermaModule_one (a : ℕ → ℤ) :
    (∀ v : glVermaModule K 1 a, ∃ c : K, v = c • Submodule.Quotient.mk 1) ∧
      (Submodule.Quotient.mk 1 : glVermaModule K 1 a) ≠ 0 ∧
      ι K (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K)) •
        (Submodule.Quotient.mk 1 : glVermaModule K 1 a) =
        (a 0 : K) • Submodule.Quotient.mk 1 := by
  let ψ : LieAlgebra.LieCharacter K (Matrix (Fin 1) (Fin 1) K) :=
    { toFun := fun y => (a 0 : K) * y 0 0
      map_add' := fun y z => by rw [Matrix.add_apply, mul_add]
      map_smul' := fun c y => by
        rw [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, smul_eq_mul, mul_left_comm]
      map_lie' := fun {y z} => by
        simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_one]
        ring }
  let φ := lift K ψ
  let I := Submodule.span (𝒰 1) (Set.range fun x : glParabolic K 1 (List.replicate 1 1) =>
    ι K (x : Matrix (Fin 1) (Fin 1) K) - algebraMap K _
      (extendCharacter (glCartan K 1) (glParabolic K 1 (List.replicate 1 1)) inf_le_left
        (glWeight K 1 a) x))
  have hgen : ∀ x : Matrix (Fin 1) (Fin 1) K, ι K x - algebraMap K _ (ψ x) ∈ I := fun x => by
    have := Submodule.subset_span (R := 𝒰 1) (Set.mem_range_self (f := fun x : glParabolic K 1
      (List.replicate 1 1) => ι K (x : Matrix (Fin 1) (Fin 1) K) - algebraMap K _
        (extendCharacter (glCartan K 1) (glParabolic K 1 (List.replicate 1 1)) inf_le_left
          (glWeight K 1 a) x)) ⟨x, mem_glParabolic_single K 1 x⟩)
    rw [extendCharacter_one] at this
    exact this
  have hI : ∀ z ∈ I, φ z = 0 := fun z hz => by
    refine Submodule.span_induction (fun w ⟨y, hy⟩ => ?_) (map_zero φ)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h => by rw [smul_eq_mul, map_mul, h, mul_zero]) hz
    rw [← hy, map_sub, AlgHom.commutes, extendCharacter_one]
    exact sub_eq_zero.mpr (lift_ι_apply K ψ _)
  let S : Subalgebra K (𝒰 1) :=
    { carrier := {u | u - algebraMap K _ (φ u) ∈ I}
      mul_mem' := fun {u v} hu hv => by
        have e : u * v - algebraMap K _ (φ (u * v)) =
            u * (v - algebraMap K _ (φ v)) + algebraMap K _ (φ v) * (u - algebraMap K _ (φ u)) := by
          rw [map_mul φ, mul_sub, mul_sub, ← Algebra.commutes (φ v) u,
            ← map_mul (algebraMap K _) (φ v), mul_comm (φ v)]
          abel
        change _ ∈ I
        rw [e]
        exact I.add_mem (I.smul_mem u hv) (I.smul_mem _ hu)
      add_mem' := fun {u v} hu hv => by
        change _ ∈ I
        rw [map_add, map_add, add_sub_add_comm]
        exact I.add_mem hu hv
      algebraMap_mem' := fun c => by
        change _ ∈ I
        simp only [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
        exact I.zero_mem }
  let ιS : Matrix (Fin 1) (Fin 1) K →ₗ⁅K⁆ S :=
    { toFun := fun x => ⟨ι K x, by
        change _ ∈ I
        rw [show φ (ι K x) = ψ x from lift_ι_apply K ψ x]
        exact hgen x⟩
      map_add' := fun x y => Subtype.ext (map_add (ι K) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (ι K) c x)
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (ι K) x y) }
  have hS : S.val.comp (lift K ιS) = AlgHom.id K _ :=
    hom_ext K (LieHom.ext fun x => by simp; rfl)
  have hall : ∀ u : 𝒰 1, u - algebraMap K _ (φ u) ∈ I := fun u => by
    have h := congrArg (fun f => f u) hS
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h
    rw [← h]
    exact (lift K ιS u).2
  have hne : (Submodule.Quotient.mk 1 : glVermaModule K 1 a) ≠ 0 := fun h0 => by
    have h1 := hI 1 ((Submodule.Quotient.mk_eq_zero _).mp h0)
    rw [map_one] at h1
    exact one_ne_zero h1
  refine ⟨fun v => ?_, hne, ?_⟩
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    refine ⟨φ u, ?_⟩
    change _ = (Submodule.Quotient.mk (φ u • (1 : 𝒰 1)) : glVermaModule K 1 a)
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [← Algebra.algebraMap_eq_smul_one]
    exact hall u
  · change (Submodule.Quotient.mk (ι K (Matrix.single 0 0 1) * (1 : 𝒰 1)) :
      glVermaModule K 1 a) = Submodule.Quotient.mk ((a 0 : K) • (1 : 𝒰 1))
    refine (Submodule.Quotient.eq _).mpr ?_
    rw [mul_one, ← Algebra.algebraMap_eq_smul_one]
    have hψ : ψ (Matrix.single 0 0 1) = (a 0 : K) := by
      change (a 0 : K) * Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K) 0 0 = _
      simp
    have := hgen (Matrix.single 0 0 1)
    rw [hψ] at this
    exact this

/-- Structural lemma: `K`-scalars commute with the action of a `K`-algebra. 
Catalogue: qt-def-parabolic-verma-module. -/
theorem smul_comm_of_tower {A M : Type*} [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] (u : A) (c : K) (w : M) : u • c • w = c • u • w := by
  rw [← algebraMap_smul A c w, ← algebraMap_smul A c (u • w), smul_smul, smul_smul,
    Algebra.commutes]

/-- Structural lemma: scalars of a field commute. 
Catalogue: qt-def-parabolic-verma-module. -/
theorem smul_smul_comm {M : Type*} [AddCommGroup M] [Module K M] (c c' : K) (w : M) :
    c • c' • w = c' • c • w := by
  rw [smul_smul, smul_smul, mul_comm]

/-- For `N = 1`, `L(a)` is nonzero and `e_11` acts on it by `a_0`. 
Catalogue: qt-def-parabolic-verma-module. -/
theorem glSimpleModule_one (a : ℕ → ℤ) :
    Nontrivial (glSimpleModule K 1 a) ∧ ∀ v : glSimpleModule K 1 a,
      ι K (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K)) • v = (a 0 : K) • v := by
  obtain ⟨hspan, hne, hw⟩ := glVermaModule_one K a
  have hbot : Submodule.supProper (𝒰 1) (glVermaModule K 1 a) = ⊥ := by
    refine eq_bot_iff.2 (sSup_le fun S (hS : S ≠ ⊤) w hw => (Submodule.mem_bot _).2 ?_)
    obtain ⟨c, rfl⟩ := hspan w
    by_cases hc : c = 0
    · subst hc
      exact zero_smul K _
    refine absurd (eq_top_iff.2 fun z _ => ?_) hS
    have h1 : Submodule.Quotient.mk 1 ∈ S := Eq.mp (congrArg (· ∈ S)
      (inv_smul_smul₀ hc (Submodule.Quotient.mk 1 : glVermaModule K 1 a)))
      (S.smul_of_tower_mem c⁻¹ hw)
    obtain ⟨c', rfl⟩ := hspan z
    exact S.smul_of_tower_mem c' h1
  refine ⟨nontrivial_of_ne (Submodule.Quotient.mk (Submodule.Quotient.mk 1)) 0 fun h0 => hne ?_,
    fun v => ?_⟩
  · have := (Submodule.Quotient.mk_eq_zero _).mp h0
    rw [hbot] at this
    exact (Submodule.mem_bot _).1 this
  · obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨c, rfl⟩ := hspan w
    change (Submodule.Quotient.mk (ι K (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K)) •
      (c • Submodule.Quotient.mk 1 : glVermaModule K 1 a)) : glSimpleModule K 1 a) =
      Submodule.Quotient.mk ((a 0 : K) • (c • Submodule.Quotient.mk 1 : glVermaModule K 1 a))
    exact congrArg Submodule.Quotient.mk ((smul_comm_of_tower K _ _ _).trans
      ((congrArg _ hw).trans (smul_smul_comm _ _ _ _)))

/-- Structural lemma: the Serre span is inside `O^p`.
Catalogue: qt-def-the-subcategory-op-0. -/
theorem glVermaSerreSpan_le (N : ℕ) (π : List ℕ) (S : Set (ℕ → ℤ)) :
    glVermaSerreSpan K N π S ≤ glParabolicCategoryO K N π := fun _ h => h.1

/-- `O^p_n ⊆ O^p_{>0}`.
Catalogue: qt-def-the-subcategory-op-0. -/
theorem glParabolicOn_le_positive (N : ℕ) (π : List ℕ) (n : ℕ) :
    glParabolicOn K N π n ≤ glParabolicOPositive K N π := fun _ h =>
  ⟨h.1, fun P hP hV => h.2 P hP fun a ha => hV a fun i hi => by have := (ha i hi).1; omega⟩

/-- The generators: a parabolic Verma of `O^p` with positive tableau lies in `O^p_{>0}`.
Catalogue: qt-def-the-subcategory-op-0. -/
theorem glParabolicVerma_mem_positive (N : ℕ) (π : List ℕ) (a : ℕ → ℤ) (ha : ∀ i < N, 0 < a i)
    (hO : glParabolicCategoryO K N π (glParabolicVerma K N π a)) :
    glParabolicOPositive K N π (glParabolicVerma K N π a) :=
  ⟨hO, fun _ _ hV => hV a ha⟩

/-- Degenerate: the Serre span of no parabolic Vermas has only zero objects (`S = ∅`).
Catalogue: qt-def-the-subcategory-op-0. -/
theorem glVermaSerreSpan_empty (N : ℕ) (π : List ℕ) (M : ModuleCat.{u} (𝒰 N))
    (hM : glVermaSerreSpan K N π ∅ M) : Limits.IsZero M :=
  hM.2 _ inferInstance (by simp)

/-- Structural lemma: a polynomial in `e` acts on an `e`-eigenvector by its value. 
Catalogue: qt-def-the-subcategory-op-0. -/
theorem aeval_smul_of_smul_eq {A M : Type*} [Ring A] [Algebra K A] [AddCommGroup M] [Module A M]
    [Module K M] [IsScalarTower K A M] (e : A) (c : K) (w : M) (hw : e • w = c • w)
    (p : Polynomial K) : Polynomial.aeval e p • w = p.eval c • w := by
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr
    (show (p - Polynomial.C (p.eval c)).IsRoot c by simp)
  have h0 : (e - algebraMap K A c) • w = 0 := by rw [sub_smul, hw, algebraMap_smul, sub_self]
  have hp : p = q * (Polynomial.X - Polynomial.C c) + Polynomial.C (p.eval c) := by
    rw [mul_comm, ← hq]; ring
  conv_lhs => rw [hp]
  rw [map_add, map_mul, add_smul, mul_smul, map_sub, Polynomial.aeval_X, Polynomial.aeval_C,
    h0, smul_zero, zero_add, Polynomial.aeval_C, algebraMap_smul]

/-- Non-instance: the trivial module `M(0)` of `gl_1` is not in `O^p_{>0}` for `π = (1)` (it lies
in no Serre class containing the `M^p(a)`, `a_0 > 0`: take the modules on which every vector is
killed by a polynomial in `e_11` not vanishing at `0`). 
Catalogue: qt-def-the-subcategory-op-0. -/
theorem glVermaModule_zero_not_mem_glParabolicOPositive :
    ¬ glParabolicOPositive ℚ 1 [1] (glVermaModule ℚ 1 0) := by
  intro h
  let e := ι ℚ (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℚ))
  let P : ObjectProperty
      (ModuleCat.{0} (UniversalEnvelopingAlgebra ℚ (Matrix (Fin 1) (Fin 1) ℚ))) :=
    fun M => ∀ v : M, ∃ p : Polynomial ℚ, p.eval 0 ≠ 0 ∧ Polynomial.aeval e p • v = 0
  have hP : P.IsSerreClass :=
    { exists_zero := ⟨ModuleCat.of _ PUnit, ModuleCat.isZero_of_subsingleton _,
        fun _ => ⟨1, by simp, Subsingleton.elim _ _⟩⟩
      prop_of_mono := fun f _ hY v => by
        obtain ⟨p, hp, hv⟩ := hY (f v)
        refine ⟨p, hp, (ModuleCat.mono_iff_injective f).1 inferInstance ?_⟩
        rw [map_smul, hv, map_zero]
      prop_of_epi := fun f _ hX v => by
        obtain ⟨w, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 inferInstance v
        obtain ⟨p, hp, hw⟩ := hX w
        exact ⟨p, hp, by rw [← map_smul, hw, map_zero]⟩
      prop_X₂_of_shortExact := fun {S} hS h₁ h₃ v => by
        obtain ⟨p, hp, hv⟩ := h₃ (S.g v)
        obtain ⟨x₁, hx⟩ := (ShortComplex.moduleCat_exact_iff S).1 hS.exact _
          (by rw [map_smul, hv] : S.g (Polynomial.aeval e p • v) = 0)
        obtain ⟨q, hq, hx₁⟩ := h₁ x₁
        refine ⟨q * p, by simp [hp, hq], ?_⟩
        rw [map_mul, mul_smul, ← hx, ← map_smul, hx₁, map_zero] }
  have hgen : ∀ a ∈ {a : ℕ → ℤ | ∀ i < 1, 0 < a i}, P (glParabolicVerma ℚ 1 [1] a) := by
    intro a ha v
    obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ v
    obtain ⟨hspan, -, hw⟩ := glVermaModule_one ℚ a
    obtain ⟨c, rfl⟩ := hspan w
    refine ⟨Polynomial.X - Polynomial.C (a 0 : ℚ), by simpa using (ha 0 one_pos).ne', ?_⟩
    change Submodule.Quotient.mk (Polynomial.aeval e (Polynomial.X - Polynomial.C (a 0 : ℚ)) •
      (c • Submodule.Quotient.mk 1 : glVermaModule ℚ 1 a)) = 0
    have := aeval_smul_of_smul_eq ℚ e (a 0 : ℚ) (c • Submodule.Quotient.mk 1 : glVermaModule ℚ 1 a)
      ((smul_comm_of_tower ℚ _ _ _).trans ((congrArg _ hw).trans (smul_smul_comm _ _ _ _)))
      (Polynomial.X - Polynomial.C (a 0 : ℚ))
    simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self,
      zero_smul] at this
    exact (congrArg Submodule.Quotient.mk this).trans (Submodule.Quotient.mk_zero _)
  obtain ⟨p, hp, hv⟩ := h.2 P hP hgen (Submodule.Quotient.mk 1)
  obtain ⟨-, hne, hw⟩ := glVermaModule_one ℚ 0
  have hv' := (aeval_smul_of_smul_eq ℚ e 0 _ (hw.trans (by simp)) p).symm.trans hv
  exact hne ((smul_eq_zero.mp hv').resolve_left hp)

/-- Degenerate: `O^p_0` (`N ≥ 1`) has only zero objects (no tableau has entries in `[1,0]`).
Catalogue: qt-def-the-subcategory-op-n-and-the-projection-functor-prn. -/
theorem isZero_of_glParabolicOn_zero (N : ℕ) (π : List ℕ) (M : ModuleCat.{u} (𝒰 (N + 1)))
    (h : glParabolicOn K (N + 1) π 0 M) : Limits.IsZero M :=
  h.2 Limits.IsZero inferInstance fun a ha => absurd (ha 0 (Nat.succ_pos N)) (by omega)

/-- `O^p_n ⊆ O^p_{n+1}`.
Catalogue: qt-def-the-subcategory-op-n-and-the-projection-functor-prn. -/
theorem glParabolicOn_mono (N : ℕ) (π : List ℕ) (n : ℕ) :
    glParabolicOn K N π n ≤ glParabolicOn K N π (n + 1) := fun _ h =>
  ⟨h.1, fun P hP hV => h.2 P hP fun a ha => hV a fun i hi => by have := ha i hi; omega⟩

/-- The generators: a parabolic Verma of `O^p` with tableau in `[1,n]` lies in `O^p_n`.
Catalogue: qt-def-the-subcategory-op-n-and-the-projection-functor-prn. -/
theorem glParabolicVerma_mem_glParabolicOn (N : ℕ) (π : List ℕ) (n : ℕ) (a : ℕ → ℤ)
    (ha : ∀ i < N, 1 ≤ a i ∧ a i ≤ n)
    (hO : glParabolicCategoryO K N π (glParabolicVerma K N π a)) :
    glParabolicOn K N π n (glParabolicVerma K N π a) :=
  ⟨hO, fun _ _ hV => hV a ha⟩

/-- Degenerate: `pr_0 = 0` for `N ≥ 1`.
Catalogue: qt-def-the-subcategory-op-n-and-the-projection-functor-prn. -/
theorem glProjection_zero (N : ℕ) (M : ModuleCat.{u} (𝒰 (N + 1))) :
    Subsingleton ((glProjection K (N + 1) 0).obj M) := by
  have hθ : glTruncationIdeal K (N + 1) 0 = ⊤ := iInf_of_empty _
  have key : ∀ z : (glProjection K (N + 1) 0).obj M, z = 0 := by
    intro z
    obtain ⟨k, hk⟩ := z.2
    have h1 := hk 1 (by rw [hθ, Ideal.top_pow]; exact Submodule.mem_top)
    have h2 : z.1 = 0 := by simpa using h1
    exact Subtype.ext h2
  exact ⟨fun x y => (key x).trans (key y).symm⟩

/-- Structural lemma: `pr_n M` lies in the blocks of `O^p_n`: it is its own primary part.
Catalogue: qt-def-the-subcategory-op-n-and-the-projection-functor-prn. -/
theorem glProjection_obj_primary (N n : ℕ) (M : ModuleCat.{u} (𝒰 N))
    (z : (glProjection K N n).obj M) :
    z ∈ primaryComponent (glTruncationIdeal K N n) ((glProjection K N n).obj M) := by
  obtain ⟨k, hk⟩ := z.2
  exact ⟨k, fun w hw => Subtype.ext (hk w hw)⟩

local notation "𝒰₁" => UniversalEnvelopingAlgebra ℚ (Matrix (Fin 1) (Fin 1) ℚ)

/-- `pr_n` keeps exactly the blocks of `[1,n]`, checked on `gl_1`, `n = 1`: every vector of `M(1)`
lies in the `θ_1`-primary part (`pr_1 M(1) = M(1)`), and `pr_1 M(0) = 0` (`e_11 - 1` is central,
lies in `θ_1` and acts on `M(0)` by `-1`).
Catalogue: qt-def-the-subcategory-op-n-and-the-projection-functor-prn. -/
theorem glProjection_one_one :
    (∀ v : glVermaModule ℚ 1 fun _ => 1,
      v ∈ primaryComponent (glTruncationIdeal ℚ 1 1) (glVermaModule ℚ 1 fun _ => 1)) ∧
    Subsingleton ((glProjection ℚ 1 1).obj (glVermaModule ℚ 1 0)) := by
  let e := ι ℚ (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : ℚ))
  have hw : ∀ a : Fin 1 → Fin 1,
      glWeight ℚ 1 (fun i => if h : i < 1 then (a ⟨i, h⟩ : ℤ) + 1 else 0) =
        glWeight ℚ 1 fun _ => 1 := fun a => by
    simp [glWeight]
  have hθ : ∀ z : Subalgebra.center ℚ 𝒰₁, z ∈ glTruncationIdeal ℚ 1 1 ↔
      (z : 𝒰₁) • (Submodule.Quotient.mk 1 : glVermaModule ℚ 1 fun _ => 1) = 0 := fun z => by
    simp only [glTruncationIdeal, Submodule.mem_iInf]
    refine ⟨fun h => ?_, fun h a => ?_⟩
    · have h0 : (z : 𝒰₁) • (Submodule.Quotient.mk 1 : vermaModuleOfWeight (glCartan ℚ 1)
          (glParabolic ℚ 1 (List.replicate 1 1)) inf_le_left (glWeight ℚ 1
            fun i => if h : i < 1 then ((0 : Fin 1 → Fin 1) ⟨i, h⟩ : ℤ) + 1 else 0)) = 0 := h 0
      rw [hw] at h0
      exact h0
    · show (z : 𝒰₁) • (Submodule.Quotient.mk 1 : vermaModuleOfWeight (glCartan ℚ 1)
          (glParabolic ℚ 1 (List.replicate 1 1)) inf_le_left (glWeight ℚ 1
            fun i => if h : i < 1 then (a ⟨i, h⟩ : ℤ) + 1 else 0)) = 0
      rw [hw]
      exact h
  refine ⟨fun v => ?_, ⟨fun x y => ?_⟩⟩
  · obtain ⟨hspan, -, -⟩ := glVermaModule_one ℚ fun _ => 1
    obtain ⟨c, rfl⟩ := hspan v
    refine ⟨1, fun z hz => ?_⟩
    rw [pow_one] at hz
    exact (smul_comm_of_tower ℚ _ _ _).trans ((congrArg (c • ·) ((hθ z).1 hz)).trans
      (smul_zero c))
  have hcomm : ∀ x y : Matrix (Fin 1) (Fin 1) ℚ, ι ℚ x * ι ℚ y = ι ℚ y * ι ℚ x := fun x y => by
    have h := LieHom.map_lie (ι ℚ) x y
    have hxy : ⁅x, y⁆ = 0 := by
      rw [Ring.lie_def]
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.mul_apply, mul_comm]
    rw [hxy, map_zero, Ring.lie_def] at h
    exact sub_eq_zero.mp h.symm
  let S := Subalgebra.centralizer ℚ ({e} : Set 𝒰₁)
  let ιS : Matrix (Fin 1) (Fin 1) ℚ →ₗ⁅ℚ⁆ S :=
    { toFun := fun x => ⟨ι ℚ x, (Subalgebra.mem_centralizer_iff ℚ).2 fun g hg => by
        rw [Set.mem_singleton_iff.mp hg]; exact hcomm _ _⟩
      map_add' := fun x y => Subtype.ext (map_add (ι ℚ) x y)
      map_smul' := fun c x => Subtype.ext (map_smul (ι ℚ) c x)
      map_lie' := fun {x y} => Subtype.ext (LieHom.map_lie (ι ℚ) x y) }
  have hS : S.val.comp (lift ℚ ιS) = AlgHom.id ℚ _ :=
    hom_ext ℚ (LieHom.ext fun x => by simp; rfl)
  have hall : ∀ u : 𝒰₁, u ∈ S := fun u => by
    have h := congrArg (fun f => f u) hS
    simp only [AlgHom.comp_apply, AlgHom.id_apply] at h
    rw [← h]
    exact (lift ℚ ιS u).2
  have hcen : e - 1 ∈ Subalgebra.center ℚ 𝒰₁ := Subalgebra.mem_center_iff.2 fun b => by
    have h := (Subalgebra.mem_centralizer_iff ℚ).1 (hall b) e rfl
    rw [mul_sub, sub_mul, mul_one, one_mul, h]
  have hc : (⟨e - 1, hcen⟩ : Subalgebra.center ℚ 𝒰₁) ∈ glTruncationIdeal ℚ 1 1 := by
    refine (hθ _).2 ?_
    obtain ⟨-, -, hw1⟩ := glVermaModule_one ℚ fun _ => 1
    change (e - 1) • _ = _
    rw [sub_smul, hw1, one_smul]
    simp
  obtain ⟨hspan0, -, hw0⟩ := glVermaModule_one ℚ 0
  have key : ∀ z : (glProjection ℚ 1 1).obj (glVermaModule ℚ 1 0), z = 0 := fun z => by
    obtain ⟨n, hn⟩ := z.2
    have h1 := hn _ (Ideal.pow_mem_pow hc n)
    have he0 : e • z.1 = (0 : ℚ) • z.1 := by
      obtain ⟨d, hd⟩ := hspan0 z.1
      rw [hd]
      exact (smul_comm_of_tower ℚ _ _ _).trans ((congrArg _ hw0).trans
        ((smul_smul_comm ℚ _ _ _).trans (congrArg (· • _) (by simp))))
    have h2 := aeval_smul_of_smul_eq ℚ e 0 z.1 he0 ((Polynomial.X - Polynomial.C 1) ^ n)
    have h3 : Polynomial.aeval e ((Polynomial.X - Polynomial.C (1 : ℚ)) ^ n) =
        (((⟨e - 1, hcen⟩ : Subalgebra.center ℚ 𝒰₁) ^ n : Subalgebra.center ℚ 𝒰₁) : 𝒰₁) := by
      simp
    rw [h3, h1] at h2
    refine Subtype.ext ((smul_eq_zero.mp h2.symm).resolve_left ?_)
    simp
  exact (key x).trans (key y).symm

/-- `x` acts on `K_χ` by `χ(x)`.
Catalogue: qt-con-the-induced-module-p-d. -/
theorem characterModule_smul {L : Type u} [LieRing L] [LieAlgebra K L]
    (χ : LieAlgebra.LieCharacter K L) (x : L) (c : K) :
    (ι K x • (show characterModule K χ from c) : K) = χ x * c := by
  change lift K χ (ι K x) * c = _
  rw [lift_ι_apply]

/-- Degenerate: the empty tensor product is the trivial one-dimensional module.
Catalogue: qt-con-the-p-representation-v-d. -/
theorem tensorList_nil {L : Type u} [LieRing L] [LieAlgebra K L] :
    Nontrivial (tensorList K ([] : List (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)))) ∧
      ∀ (x : L) (v : tensorList K ([] : List (ModuleCat.{u} (UniversalEnvelopingAlgebra K L)))),
        ι K x • v = 0 := by
  refine ⟨inferInstanceAs (Nontrivial K), fun x v => ?_⟩
  change lift K (0 : LieAlgebra.LieCharacter K L) (ι K x) * (show K from v) = 0
  rw [lift_ι_apply]
  exact zero_mul (show K from v)

/-- Degenerate: `V_0 = 0`.
Catalogue: qt-con-the-p-representation-v-d. -/
theorem glFlagStep_zero (N : ℕ) (π : List ℕ) (v : glFlagStep K N π 0) : v = 0 := by
  obtain ⟨w, h⟩ := v
  rw [Submodule.span_eq_bot.mpr fun w hw => by
    obtain ⟨i, hi, -⟩ := hw; simp [Pyramid.colStart] at hi] at h
  exact Subtype.ext ((Submodule.mem_bot _).mp h)

/-- `V_m` is the flag step: `e_i ∈ V_m` for every `i < π_1 + ⋯ + π_m`.
Catalogue: qt-con-the-p-representation-v-d. -/
theorem single_mem_glFlagStep (N : ℕ) (π : List ℕ) (m : ℕ) (i : Fin N)
    (hi : i.1 < Pyramid.colStart π m) :
    ∃ w : glFlagStep K N π m, ((w.1 : _) : Fin N → K) = Pi.single i 1 :=
  ⟨⟨Pi.single i 1, Submodule.subset_span ⟨i, hi, rfl⟩⟩, rfl⟩

/-- `V_{ℓ+1} = V = K^N` when `π_1 + ⋯ + π_ℓ = N`.
Catalogue: qt-con-the-p-representation-v-d. -/
theorem glFlagStep_top (N : ℕ) (π : List ℕ) (hπ : π.sum = N) (v : Fin N → K) :
    ∃ w : glFlagStep K N π (π.length + 1), ((w.1 : _) : Fin N → K) = v := by
  have hc : Pyramid.colStart π (π.length + 1) = N := by
    rw [Pyramid.colStart, List.take_of_length_le (by omega), hπ]
  let U := UniversalEnvelopingAlgebra K (glParabolic K N π)
  let M := (ModuleCat.restrictScalars
    (lift K ((ι K).comp (glParabolic K N π).incl)).toRingHom).obj (glNaturalModule K N)
  have hs : ∀ (c : K) (i : Fin N),
      (algebraMap K U c • (show M from Pi.single i 1) : Fin N → K) = Pi.single i c := by
    intro c i
    rw [ModuleCat.restrictScalars.smul_def]
    erw [ModuleCat.restrictScalars.smul_def]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    change (algebraMap K (Module.End K (Fin N → K)) c) (Pi.single i 1 : Fin N → K) = _
    rw [Module.algebraMap_end_apply, ← Pi.single_smul, smul_eq_mul, mul_one]
  have hv : (show M from v) = ∑ i, algebraMap K U (v i) • (show M from Pi.single i 1) := by
    change _ = (∑ i, (algebraMap K U (v i) • (show M from Pi.single i 1) : Fin N → K) :
      Fin N → K)
    simp only [hs]
    exact (Finset.univ_sum_single v).symm
  refine ⟨⟨v, ?_⟩, rfl⟩
  change (show M from v) ∈ _
  rw [hv]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, hc ▸ i.2, rfl⟩)

/-- For `κ ≡ d` every factor of `V^d_κ` is `V_1`.
Catalogue: qt-con-the-p-representation-v-d. -/
theorem glFlagTensor_const (N : ℕ) (π : List ℕ) (d : ℕ) :
    glFlagTensor K N π (fun _ => d) d = tensorList K (List.replicate d (glFlagStep K N π 1)) := by
  unfold glFlagTensor
  congr 1
  rw [← List.ofFn_const]
  congr 1
  funext t
  rw [Finset.filter_false_of_mem fun j _ => Nat.not_le.mpr t.2, Finset.card_empty]

/-- `C_{-ρ}` is the `ρ`-shifted highest weight of the ground state: `e_ii ↦ a_i + i`.
Catalogue: qt-con-the-induced-module-p-d. -/
theorem glGroundCharacter_single (N : ℕ) (π : List ℕ) (i : Fin N)
    (hi : Matrix.single i i (1 : K) ∈ glParabolic K N π) :
    glGroundCharacter K N π ⟨_, hi⟩ = ((Pyramid.groundState π i + i : ℤ) : K) := by
  change ∑ j : Fin N, _ * Matrix.single i i (1 : K) j j = _
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj])
    (by simp)]
  simp [Pyramid.groundState]

/-- Structural lemma: `x ∈ 𝔭` acts on `c ⊗ c' ∈ K_χ ⊗ K_0` by `χ(x)`. 
Catalogue: qt-con-the-induced-module-p-d. -/
theorem tensorObj_character_smul {L : Type u} [LieRing L] [LieAlgebra K L]
    (χ : LieAlgebra.LieCharacter K L) (x : L) (c c' : K) :
    ι K x • Bialgebra.TensorObj.equiv K (characterModule K χ) (characterModule K 0)
      ((show characterModule K χ from c) ⊗ₜ[K] (show characterModule K 0 from c')) =
      Bialgebra.TensorObj.equiv K (characterModule K χ) (characterModule K 0)
      ((show characterModule K χ from χ x * c) ⊗ₜ[K] (show characterModule K 0 from c')) := by
  change Bialgebra.tensorAction K _ _ (ι K x) _ = _
  have hΔ : Bialgebra.comulAlgHom K (UniversalEnvelopingAlgebra K L) (ι K x) =
      ι K x ⊗ₜ 1 + 1 ⊗ₜ ι K x := by
    change lift K (primitiveLieHom K L) (ι K x) = _
    rw [lift_ι_apply]
    rfl
  have hχ : ∀ (ψ : LieAlgebra.LieCharacter K L) (y : L) (c : K),
      (ι K y • (show characterModule K ψ from c) : K) = ψ y * c := fun ψ y c => by
    change lift K ψ (ι K y) * c = _
    rw [lift_ι_apply]
  simp only [Bialgebra.tensorAction, AlgHom.comp_apply, hΔ, map_add,
    Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply, map_one]
  erw [LinearMap.add_apply, AlgebraTensorModule.map_tmul, AlgebraTensorModule.map_tmul]
  simp only [Algebra.lsmul_coe]
  erw [hχ, hχ, LieHom.zero_apply, zero_mul, tmul_zero, add_zero]
  rfl

/-- `P^0_κ` for `N = 1`, `π = (1)`: the generator `1 ⊗ (1 ⊗ 1)` is nonzero and `e_11`
acts on it by `a_0 + 0 = 1`, `a = (1)` the ground state. 
Catalogue: qt-con-the-induced-module-p-d. -/
theorem glInducedModule_one_generator (κ : Fin [1].length → ℕ) :
    ∃ g : glInducedModule K 1 [1] κ 0, g ≠ 0 ∧
      ι K (Matrix.single (0 : Fin 1) (0 : Fin 1) (1 : K)) • g = g := by
  let 𝔭 := glParabolic K 1 [1]
  let χ := glGroundCharacter K 1 [1]
  let V : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭) := characterModule K χ
  let W : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭) := glFlagTensor K 1 [1] κ 0
  let M : ModuleCat.{u} (UniversalEnvelopingAlgebra K 𝔭) :=
    ModuleCat.of (UniversalEnvelopingAlgebra K 𝔭) (Bialgebra.TensorObj K V W)
  let f := lift K ((ι K).comp 𝔭.incl)
  letI : Module K M := ModuleCat.moduleOfAlgebraModule M
  have hχ : ∀ y : 𝔭, χ y = (y : Matrix (Fin 1) (Fin 1) K) 0 0 := fun y => by
    simp [χ, glGroundCharacter, Pyramid.colStart, Pyramid.columnOf]
  let ψ : LieAlgebra.LieCharacter K (Matrix (Fin 1) (Fin 1) K) :=
    { toFun := fun y => y 0 0
      map_add' := fun y z => Matrix.add_apply y z 0 0
      map_smul' := fun c y => Matrix.smul_apply c y 0 0
      map_lie' := fun {y z} => by
        simp [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, mul_comm] }
  let φ := lift K ψ
  have hφf : φ.comp f = lift K χ := hom_ext K (LieHom.ext fun y => by
    show φ (f (ι K y)) = lift K χ (ι K y)
    rw [lift_ι_apply, lift_ι_apply, hχ]
    exact lift_ι_apply K ψ (y : Matrix (Fin 1) (Fin 1) K))
  let ev₀ : V ⊗[K] W →ₗ[K] K := TensorProduct.lift (LinearMap.mk₂ K
    (fun (c : V) (c' : W) => (show K from c) * (show K from c'))
    (fun (c₁ c₂ c' : K) => add_mul c₁ c₂ c')
    (fun (k c c' : K) => show lift K χ (algebraMap K _ k) * c * c' = k * (c * c') by
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_assoc])
    (fun (c c₁ c₂ : K) => mul_add c c₁ c₂)
    (fun (k c c' : K) => show c * (lift K 0 (algebraMap K _ k) * c') = k * (c * c') by
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply, mul_left_comm]))
  have hTA : Bialgebra.tensorAction K V W = (Algebra.ofId K _).comp (lift K χ) :=
    hom_ext K (LieHom.ext fun y => TensorProduct.ext' fun c c' => by
      have h := tensorObj_character_smul K χ y c c'
      simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom, AlgHom.comp_apply,
        lift_ι_apply, Algebra.ofId_apply, Module.algebraMap_end_apply]
      refine h.trans ?_
      change (show V from χ y * (show K from c)) ⊗ₜ[K] (show W from c') =
        (show V from lift K χ (algebraMap K _ (χ y)) * (show K from c)) ⊗ₜ[K] (show W from c')
      rw [AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply])
  let ev : M →ₗ[K] K :=
    { toFun := fun m => ev₀ m
      map_add' := fun m m' => map_add ev₀ m m'
      map_smul' := fun k (m : V ⊗[K] W) => by
        change ev₀ (Bialgebra.tensorAction K V W (algebraMap K _ k) m) = k * ev₀ m
        rw [AlgHom.commutes, Module.algebraMap_end_apply, map_smul, smul_eq_mul] }
  have hT : ∀ (a : UniversalEnvelopingAlgebra K 𝔭) (m : M), ev (a • m) = φ (f a) * ev m :=
    fun a (m : V ⊗[K] W) => by
      change ev₀ (Bialgebra.tensorAction K V W a m) = φ (f a) * ev₀ m
      rw [hTA, AlgHom.comp_apply, Algebra.ofId_apply, Module.algebraMap_end_apply, map_smul,
        smul_eq_mul, ← AlgHom.comp_apply, hφf]
  let Φ : (𝒰 1) ⊗[K] M →ₗ[K] K := TensorProduct.lift ((LinearMap.mul K K).compl₁₂ φ.toLinearMap ev)
  have hΦb : ∀ (b : 𝒰 1) (z : (𝒰 1) ⊗[K] M), Φ (b • z) = φ b * Φ z := fun b z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul u m =>
      rw [TensorProduct.smul_tmul']
      simp [Φ, mul_assoc]
    | add z z' hz hz' => rw [smul_add, map_add, hz, hz', map_add, mul_add]
  have hΦ : ∀ z ∈ ModuleCat.inductionRelations f M, Φ z = 0 := fun z hz => by
    refine Submodule.span_induction (fun w ⟨⟨a, m⟩, hw⟩ => ?_) (map_zero Φ)
      (fun _ _ _ _ h1 h2 => by rw [map_add, h1, h2, add_zero])
      (fun r _ _ h => by rw [hΦb, h, mul_zero]) hz
    rw [← hw]
    simp only [map_sub, Φ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply,
      LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_one, one_mul]
    rw [hT, sub_self]
  let m0 : M := Bialgebra.TensorObj.equiv K V W ((show V from (1 : K)) ⊗ₜ[K] (show W from (1 : K)))
  refine ⟨Submodule.Quotient.mk ((1 : 𝒰 1) ⊗ₜ[K] m0), fun h0 => ?_, ?_⟩
  · have h1 := hΦ _ ((Submodule.Quotient.mk_eq_zero _).mp h0)
    simp only [Φ, TensorProduct.lift.tmul, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      AlgHom.toLinearMap_apply, map_one, one_mul] at h1
    change (1 : K) * 1 = 0 at h1
    exact one_ne_zero ((one_mul (1 : K)).symm.trans h1)
  · let h' : 𝔭 := ⟨Matrix.single 0 0 1, mem_glParabolic_single K 1 _⟩
    have hm : (ι K h' • m0 : M) = m0 := by
      refine (tensorObj_character_smul K χ h' 1 1).trans ?_
      rw [hχ]
      simp [h']
      rfl
    have hf : f (ι K h') = ι K (Matrix.single 0 0 1) := by
      simp only [f, lift_ι_apply]
      rfl
    change Submodule.Quotient.mk (ι K (Matrix.single 0 0 1) • ((1 : 𝒰 1) ⊗ₜ[K] m0)) =
      Submodule.Quotient.mk ((1 : 𝒰 1) ⊗ₜ[K] m0)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, ← hf]
    refine (Submodule.Quotient.eq _).mpr ?_
    have := Submodule.subset_span (R := 𝒰 1) (Set.mem_range_self (f := fun p :
      UniversalEnvelopingAlgebra K 𝔭 × M => f p.1 ⊗ₜ[K] p.2 - (1 : 𝒰 1) ⊗ₜ[K] (p.1 • p.2))
      (ι K h', m0))
    rw [hm] at this
    exact this

/-- Degenerate: for `d = 0`, `gl_N` acts on `P ⊗ K` through `P`.
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glTensorAction_zero (N : ℕ) (P : ModuleCat.{u} (𝒰 N)) (x : Matrix (Fin N) (Fin N) K) :
    glTensorAction K N 0 P x = TensorProduct.map (Algebra.lsmul K K P (ι K x)) LinearMap.id := by
  simp [glTensorAction]

/-- `T_1` acts on `P ⊗ V ⊗ V` by swapping the two copies of `V`.
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem DegenerateAffineHeckeAction.map_T_tprod {N : ℕ} {P : ModuleCat.{u} (𝒰 N)}
    (ρ : DegenerateAffineHeckeAction K N 2 P) (p : P) (v : Fin 2 → Fin N → K) :
    ρ.toAlgHom (DegenerateAffineHecke.T K ⟨0, by decide⟩) (p ⊗ₜ PiTensorProduct.tprod K v) =
      p ⊗ₜ PiTensorProduct.tprod K ![v 1, v 0] := by
  rw [ρ.map_T]
  simp only [LinearMap.lTensor_tmul, LinearEquiv.coe_coe, PiTensorProduct.reindex_tprod]
  congr 2
  funext i
  fin_cases i <;> rfl

/-- On `V ⊗ V` (`N = 2`, `P = V`) the Casimir tensor `Ω_{01}` is the flip:
`Ω_{01}(e_0 ⊗ e_1) = e_1 ⊗ e_0`.
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glTensorCasimir_flip :
    glTensorCasimir K 2 1 (glNaturalModule K 2) 0
      ((show glNaturalModule K 2 from Pi.single 0 1) ⊗ₜ
        PiTensorProduct.tprod K fun _ => (Pi.single 1 1 : Fin 2 → K)) =
      (show glNaturalModule K 2 from Pi.single 1 1) ⊗ₜ
        PiTensorProduct.tprod K fun _ => (Pi.single 0 1 : Fin 2 → K) := by
  have hs : ∀ i j k : Fin 2, Matrix.toLin' (Matrix.single i j (1 : K)) (Pi.single k 1) =
      if j = k then Pi.single i 1 else 0 := fun i j k => by
    ext r
    by_cases h : j = k <;> by_cases h' : i = r <;>
      simp [h, h', Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply, eq_comm]
  have hP : ∀ i j k : Fin 2, ι K (Matrix.single i j (1 : K)) • (show glNaturalModule K 2 from
      Pi.single k 1) = if j = k then (show glNaturalModule K 2 from Pi.single i 1) else 0 :=
    fun i j k => by
      change (lift K _ (ι K _) : Module.End K (Fin 2 → K)) (Pi.single k 1) = _
      rw [lift_ι_apply]
      exact hs i j k
  have h1 : ∀ s : Fin 1, s = 0 := fun s => Subsingleton.elim _ _
  have hz : (PiTensorProduct.tprod K fun _ : Fin 1 => (0 : Fin 2 → K)) = 0 :=
    (PiTensorProduct.tprod K).map_coord_zero 0 rfl
  simp only [glTensorCasimir, LinearMap.add_apply, Fin.sum_univ_two]
  erw [TensorProduct.map_tmul, TensorProduct.map_tmul, TensorProduct.map_tmul,
    TensorProduct.map_tmul]
  simp only [Algebra.lsmul_coe, glFactorMap, PiTensorProduct.map_tprod, h1, if_true, hP, hs]
  simp [hz]
  exact TensorProduct.tmul_zero _ _

/-- Structural lemma: `x ↦ x_t` is the linear map `z ↦ id ⊗ ⋯ ⊗ z ⊗ ⋯ ⊗ id`. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glFactorMap_eq (N d : ℕ) (t : Fin d) (z : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d t z = (PiTensorProduct.mapMultilinear K (fun _ : Fin d => Fin N → K)
      (fun _ : Fin d => Fin N → K)).toLinearMap (fun _ => LinearMap.id) t (Matrix.toLin' z) := by
  change PiTensorProduct.map _ = PiTensorProduct.map _
  congr 1
  funext s
  simp [Function.update_apply]

/-- Structural lemma: `(xy)_t = x_t y_t`. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glFactorMap_mul (N d : ℕ) (t : Fin d) (x y : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d t (x * y) = glFactorMap K N d t x * glFactorMap K N d t y := by
  unfold glFactorMap
  rw [← PiTensorProduct.map_mul]
  congr 1
  funext s
  split_ifs
  · exact Matrix.toLin'_mul x y
  · rfl

/-- Structural lemma: `x_t` and `y_a` commute for `t ≠ a`. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glFactorMap_commute (N d : ℕ) {t a : Fin d} (h : t ≠ a) (x y : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d t x * glFactorMap K N d a y =
      glFactorMap K N d a y * glFactorMap K N d t x := by
  unfold glFactorMap
  rw [← PiTensorProduct.map_mul, ← PiTensorProduct.map_mul]
  congr 1
  funext s
  by_cases hs : s = t
  · subst hs; simp [h]; rfl
  · by_cases hs' : s = a
    · subst hs'; simp [hs]; rfl
    · simp [hs, hs']

/-- Structural lemma: the action on a pure tensor. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glTensorAction_tmul (N d : ℕ) (P : ModuleCat.{u} (𝒰 N)) (x : Matrix (Fin N) (Fin N) K)
    (p : P) (t : PiTensorProduct K fun _ : Fin d => Fin N → K) :
    glTensorAction K N d P x (p ⊗ₜ t) =
      (ι K x • p) ⊗ₜ t + p ⊗ₜ (∑ s : Fin d, glFactorMap K N d s x) t := by
  simp [glTensorAction]

/-- Structural lemma: `⁅Σ_t f_t, Σ_t g_t⁆ = Σ_t ⁅f_t, g_t⁆` when `f_t`, `g_s` commute for `t ≠ s`. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem sum_mul_sum_sub_sum_mul_sum {R : Type*} [Ring R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : ι → R) (hfg : ∀ t s, t ≠ s → f t * g s = g s * f t) :
    (∑ t, f t) * (∑ t, g t) - (∑ t, g t) * (∑ t, f t) = ∑ t, (f t * g t - g t * f t) := by
  rw [Finset.sum_mul (s := Finset.univ) (f := f), Finset.mul_sum (s := Finset.univ) (f := f),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single t (fun s _ hs => by rw [hfg t s (Ne.symm hs), sub_self]) (by simp)]

/-- Structural lemma: `⁅Σ_t x_t, Σ_t y_t⁆ = Σ_t ⁅x, y⁆_t`. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glFactorSum_lie (N d : ℕ) (x y : Matrix (Fin N) (Fin N) K) :
    (∑ t : Fin d, glFactorMap K N d t x) * (∑ t : Fin d, glFactorMap K N d t y) -
      (∑ t : Fin d, glFactorMap K N d t y) * (∑ t : Fin d, glFactorMap K N d t x) =
      ∑ t : Fin d, glFactorMap K N d t (x * y - y * x) := by
  refine (sum_mul_sum_sub_sum_mul_sum (R := Module.End K _) (fun t => glFactorMap K N d t x)
    (fun t => glFactorMap K N d t y) fun t s h => by exact glFactorMap_commute K N d h x y).trans ?_
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← glFactorMap_mul, ← glFactorMap_mul, glFactorMap_eq, glFactorMap_eq, glFactorMap_eq,
    map_sub, map_sub]

/-- `x ↦ x ⊗ 1 + Σ_t x_t` is a Lie algebra action of `gl_N` on `P ⊗ V^{⊗d}`. 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glTensorAction_lie (N d : ℕ) (P : ModuleCat.{u} (𝒰 N)) (x y : Matrix (Fin N) (Fin N) K) :
    glTensorAction K N d P ⁅x, y⁆ = ⁅glTensorAction K N d P x, glTensorAction K N d P y⁆ := by
  rw [Ring.lie_def, Ring.lie_def]
  refine TensorProduct.ext' fun p t => ?_
  have hι : ι K (x * y - y * x) = ι K x * ι K y - ι K y * ι K x := by
    have h := (ι K (L := Matrix (Fin N) (Fin N) K)).map_lie x y
    simpa only [Ring.lie_def] using h
  have hS := congrArg (fun f => f t) (glFactorSum_lie K N d x y)
  simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sub_apply] at hS
  simp only [LinearMap.sub_apply, Module.End.mul_apply, glTensorAction_tmul, map_add, hι,
    sub_smul, mul_smul, ← hS, sub_tmul, tmul_sub]
  abel

/-- `P ⊗ V^{⊗d}` is a `U(gl_N)`-module: the diagonal action extends to an algebra map
`U(gl_N) → End_K(P ⊗ V^{⊗d})` (from `glTensorAction_lie`). 
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem exists_algHom_glTensorAction (N d : ℕ) (P : ModuleCat.{u} (𝒰 N)) :
    ∃ φ : (𝒰 N) →ₐ[K] Module.End K (glTensorSpace K N d P),
      ∀ x, φ (ι K x) = glTensorAction K N d P x :=
  ⟨lift K
    { toFun := glTensorAction K N d P
      map_add' x y := TensorProduct.ext' fun p t => by
        simp only [LinearMap.add_apply, glTensorAction_tmul, map_add, add_smul, add_tmul,
          glFactorMap_eq, Finset.sum_add_distrib, LinearMap.add_apply, tmul_add]
        abel
      map_smul' c x := TensorProduct.ext' fun p t => by
        simp only [LinearMap.smul_apply, glTensorAction_tmul, map_smul, glFactorMap_eq,
          RingHom.id_apply, smul_tmul', tmul_smul, smul_add, ← Finset.smul_sum,
          LinearMap.smul_apply, smul_assoc]
      map_lie' := glTensorAction_lie K N d P _ _ }, fun x => lift_ι_apply K _ x⟩

/-- `X_1` acts on `Hom_{gl_N}(P ⊗ V^{⊗d}, M)` by precomposition with `Ω_{01}`.
Catalogue: qt-con-the-functor-hom-gln-p-v-d-op-h-mod. -/
theorem DegenerateAffineHeckeAction.homModule_X {N d : ℕ} {P : ModuleCat.{u} (𝒰 N)}
    {c : K →₀ ℕ} (ρ : DegenerateAffineHeckeAction K N d P)
    (hρ : ∀ a : Fin d, a.1 = 0 → ρ.toAlgHom (Polynomial.aeval (DegenerateAffineHecke.X K a)
      (DegenerateAffineHecke.cyclotomicPoly K c)) = 0)
    (M : ModuleCat.{u} (𝒰 N)) (f : glHomSpace K N d P M) (a : Fin d) (ha : a.1 = 0) :
    letI := ρ.homModule hρ M
    ((MulOpposite.op (RingQuot.mkAlgHom K _ (DegenerateAffineHecke.X K a) :
      DegenerateAffineHecke.Cyclotomic K d c) •
      f : glHomSpace K N d P M) : _ →ₗ[K] M) = f.1 ∘ₗ glTensorCasimir K N d P a := by
  change f.1 ∘ₗ ρ.cyclotomic hρ _ = _
  rw [DegenerateAffineHeckeAction.cyclotomic, MulOpposite.unop_op,
    RingQuot.liftAlgHom_mkAlgHom_apply]
  exact congrArg _ (ρ.map_X a ha)

/-- Structural lemma: elements of `Hom_{gl_N}(P ⊗ V^{⊗d}, M)` are `gl_N`-maps.
Catalogue: qt-con-the-functor-hom-gln-p-v-d-op-h-mod. -/
theorem glHomSpace_equivariant (N d : ℕ) (P M : ModuleCat.{u} (𝒰 N))
    (f : glHomSpace K N d P M) (x : Matrix (Fin N) (Fin N) K) (t : glTensorSpace K N d P) :
    f.1 (glTensorAction K N d P x t) = ι K x • f.1 t :=
  LinearMap.congr_fun (f.2 x) t

/-- Degenerate: for `d = 0`, `p ⊗ c ↦ c • p` is a `gl_N`-map `P ⊗ K → P`. 
Catalogue: qt-con-the-functor-hom-gln-p-v-d-op-h-mod. -/
theorem glHomSpace_zero_rid (N : ℕ) (P : ModuleCat.{u} (𝒰 N)) :
    (TensorProduct.rid K P ∘ₗ LinearMap.lTensor P
      (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap) ∈ glHomSpace K N 0 P P := by
  intro x
  refine TensorProduct.ext' fun p t => ?_
  simp only [glTensorAction_tmul, Finset.univ_eq_empty, Finset.sum_empty, LinearMap.zero_apply,
    tmul_zero, add_zero, LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
    TensorProduct.rid_tmul, Algebra.lsmul_coe]
  exact smul_comm _ _ _

end UniversalEnvelopingAlgebra

namespace UniversalEnvelopingAlgebra.PrepWitness

section Casimir

variable {K : Type u} [Field K] {N : ℕ} {E : Type*} [AddCommGroup E] [Module K E]

/-- Structural lemma: `e_ij y = Σ_l y_jl e_il`. -/
theorem single_mul_eq_sum (i j : Fin N) (y : Matrix (Fin N) (Fin N) K) :
    Matrix.single i j 1 * y = ∑ l : Fin N, y j l • Matrix.single i l 1 := by
  ext a b
  by_cases h : i = a <;> simp [h, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply]

/-- Structural lemma: `y e_ji = Σ_k y_kj e_ki`. -/
theorem mul_single_eq_sum (i j : Fin N) (y : Matrix (Fin N) (Fin N) K) :
    y * Matrix.single j i 1 = ∑ k : Fin N, y k j • Matrix.single k i 1 := by
  ext a b
  by_cases h : i = b <;> simp [h, Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply]

/-- Structural lemma: `Σ_{i,j} e_ij y ⊗ e_ji = Σ_{i,j} e_ij ⊗ y e_ji` for any bilinear map. -/
theorem casimir_mul_left (B : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] E)
    (y : Matrix (Fin N) (Fin N) K) :
    ∑ i : Fin N, ∑ j : Fin N, B (Matrix.single i j 1 * y) (Matrix.single j i 1) =
      ∑ i : Fin N, ∑ j : Fin N, B (Matrix.single i j 1) (y * Matrix.single j i 1) := by
  simp only [single_mul_eq_sum, mul_single_eq_sum, map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- Structural lemma: `y e_ij = Σ_k y_ki e_kj`. -/
theorem mul_single_eq_sum' (i j : Fin N) (y : Matrix (Fin N) (Fin N) K) :
    y * Matrix.single i j 1 = ∑ k : Fin N, y k i • Matrix.single k j 1 :=
  mul_single_eq_sum j i y

/-- Structural lemma: `Σ_{i,j} y e_ij ⊗ e_ji = Σ_{i,j} e_ij ⊗ e_ji y` for any bilinear map. -/
theorem casimir_mul_right (B : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] E)
    (y : Matrix (Fin N) (Fin N) K) :
    ∑ i : Fin N, ∑ j : Fin N, B (y * Matrix.single i j 1) (Matrix.single j i 1) =
      ∑ i : Fin N, ∑ j : Fin N, B (Matrix.single i j 1) (Matrix.single j i 1 * y) := by
  simp only [single_mul_eq_sum, mul_single_eq_sum', map_sum, map_smul, LinearMap.sum_apply,
    LinearMap.smul_apply]
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

/-- Structural lemma: `Σ_{i,j} (⁅e_ij, x⁆ ⊗ e_ji + e_ij ⊗ ⁅e_ji, x⁆) = 0` for any bilinear map. -/
theorem casimir_sum_zero (B : Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] E)
    (x : Matrix (Fin N) (Fin N) K) :
    ∑ i : Fin N, ∑ j : Fin N, (B (Matrix.single i j 1 * x - x * Matrix.single i j 1)
      (Matrix.single j i 1) + B (Matrix.single i j 1)
        (Matrix.single j i 1 * x - x * Matrix.single j i 1)) = 0 := by
  simp only [map_sub, LinearMap.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    casimir_mul_left, casimir_mul_right]
  abel

local notation "𝔢[" i "," j "]" => Matrix.single i j (1 : _)

/-- Structural lemma: reordering a fourfold sum. -/
theorem sum4_comm {R : Type*} [AddCommMonoid R] (f : Fin N → Fin N → Fin N → Fin N → R) :
    ∑ k, ∑ l, ∑ i, ∑ j, f k l i j = ∑ i, ∑ j, ∑ k, ∑ l, f k l i j := by
  exact (Finset.sum_congr rfl fun _ _ => Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ => Finset.sum_comm)).trans
    (Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ => Finset.sum_comm))

/-- Structural lemma: termwise equality of fourfold sums. -/
theorem sum4_congr {R : Type*} [AddCommMonoid R] {f g : Fin N → Fin N → Fin N → Fin N → R}
    (h : ∀ i j k l, f i j k l = g i j k l) :
    ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ i, ∑ j, ∑ k, ∑ l, g i j k l := by
  simp only [h]

/-- Structural lemma: `⁅Σ A(e_ij) Z₀(e_ji), Σ A(e_ij) Z₁(e_ji) + Σ Z₀(e_kl) Z₁(e_lk)⁆ = 0`. -/
theorem casimir_flip_commute {R : Type*} [Ring R] [Algebra K R]
    (A Z₀ Z₁ : Matrix (Fin N) (Fin N) K →ₗ[K] R)
    (hA₀ : ∀ y z, Commute (A y) (Z₀ z)) (hA₁ : ∀ y z, Commute (A y) (Z₁ z))
    (hZ : ∀ z w, Commute (Z₀ z) (Z₁ w)) (hA : ∀ y x, A y * A x - A x * A y = A (y * x - x * y))
    (hZ₀ : ∀ z w, Z₀ (z * w) = Z₀ z * Z₀ w) :
    Commute (∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i]))
      (∑ i, ∑ j, A (𝔢[i,j]) * Z₁ (𝔢[j,i]) + ∑ k, ∑ l, Z₀ (𝔢[k,l]) * Z₁ (𝔢[l,k])) := by
  refine sub_eq_zero.mp ?_
  have h1 : (∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i])) * ∑ k, ∑ l, A (𝔢[k,l]) * Z₁ (𝔢[l,k]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[i,j]) * A (𝔢[k,l]) * (Z₀ (𝔢[j,i]) * Z₁ (𝔢[l,k])) := by
    refine Eq.trans ?_ (sum4_comm fun k l i j =>
      A (𝔢[i,j]) * A (𝔢[k,l]) * (Z₀ (𝔢[j,i]) * Z₁ (𝔢[l,k])))
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun k l i j => ?_
    rw [mul_assoc, (hA₀ (𝔢[k,l]) (𝔢[j,i])).symm.left_comm, ← mul_assoc]
  have h2 : (∑ k, ∑ l, A (𝔢[k,l]) * Z₁ (𝔢[l,k])) * ∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[k,l]) * A (𝔢[i,j]) * (Z₀ (𝔢[j,i]) * Z₁ (𝔢[l,k])) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun i j k l => ?_
    rw [mul_assoc, (hA₁ (𝔢[i,j]) (𝔢[l,k])).symm.left_comm, (hZ (𝔢[j,i]) (𝔢[l,k])).symm.eq,
      ← mul_assoc]
  have h3 : (∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i])) * ∑ k, ∑ l, Z₀ (𝔢[k,l]) * Z₁ (𝔢[l,k]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[i,j]) * Z₀ (𝔢[j,i] * 𝔢[k,l]) * Z₁ (𝔢[l,k]) := by
    refine Eq.trans ?_ (sum4_comm fun k l i j =>
      A (𝔢[i,j]) * Z₀ (𝔢[j,i] * 𝔢[k,l]) * Z₁ (𝔢[l,k]))
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun k l i j => ?_
    simp only [hZ₀, mul_assoc]
  have h4 : (∑ k, ∑ l, Z₀ (𝔢[k,l]) * Z₁ (𝔢[l,k])) * ∑ i, ∑ j, A (𝔢[i,j]) * Z₀ (𝔢[j,i]) =
      ∑ i, ∑ j, ∑ k, ∑ l, A (𝔢[i,j]) * Z₀ (𝔢[k,l] * 𝔢[j,i]) * Z₁ (𝔢[l,k]) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    refine sum4_congr fun i j k l => ?_
    rw [mul_assoc, (hA₁ (𝔢[i,j]) (𝔢[l,k])).symm.left_comm, (hA₀ (𝔢[i,j]) (𝔢[k,l])).symm.left_comm,
      (hZ (𝔢[j,i]) (𝔢[l,k])).symm.eq]
    simp only [hZ₀, mul_assoc]
  let B : Fin N → Fin N → Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K] R :=
    fun k l => ((LinearMap.mul K R).compl₁₂ A Z₀).compr₂ (LinearMap.mulRight K (Z₁ (𝔢[l,k])))
  have hB : ∀ k l u v, B k l u v = A u * Z₀ v * Z₁ (𝔢[l,k]) := fun _ _ _ _ => rfl
  rw [mul_add, add_mul, h1, h3, h2, h4]
  have h5 := Finset.sum_eq_zero (s := Finset.univ) fun k (_ : k ∈ Finset.univ) =>
    Finset.sum_eq_zero (s := Finset.univ) fun l (_ : l ∈ Finset.univ) =>
      casimir_sum_zero (B k l) (𝔢[k,l])
  rw [sum4_comm] at h5
  rw [← h5]
  simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine sum4_congr fun i j k l => ?_
  rw [hB, hB, ← hA, map_sub]
  noncomm_ring

end Casimir

section RingLemmas

variable {R : Type*} [Ring R]

/-- Structural lemma: a double sum commutes with `A` when its commutators sum to zero. -/
theorem commute_sum_sum {ι κ : Type*} (s : Finset ι) (t : Finset κ) (b c : ι → κ → R) (A : R)
    (h : ∀ i j, b i j * A - A * b i j = c i j) (hc : ∑ i ∈ s, ∑ j ∈ t, c i j = 0) :
    Commute (∑ i ∈ s, ∑ j ∈ t, b i j) A := by
  refine sub_eq_zero.mp ?_
  simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, h, hc]

/-- Structural lemma: `⁅c, Σ_t f_t⁆ = ⁅c, f_a⁆` when `c` commutes with every other `f_t`. -/
theorem mul_sum_sub_sum_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → R) (c : R) (a : ι)
    (h : ∀ t, t ≠ a → c * f t = f t * c) :
    c * ∑ t, f t - (∑ t, f t) * c = c * f a - f a * c := by
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single a (fun t _ ht => by rw [h t ht, sub_self]) (by simp)]

end RingLemmas

section Linear

variable (K : Type u) [Field K] {N d : ℕ}
  (P : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))

/-- Structural lemma: `⁅f ⊗ g, h ⊗ 1⁆ = ⁅f, h⁆ ⊗ g`. -/
theorem map_comm_rTensor {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] (f h : Module.End K M₁) (g : Module.End K M₂) :
    (TensorProduct.map f g : Module.End K (M₁ ⊗[K] M₂)) * TensorProduct.map h LinearMap.id -
      TensorProduct.map h LinearMap.id * TensorProduct.map f g =
      TensorProduct.map (f * h - h * f) g := by
  refine TensorProduct.ext' fun m v => ?_
  simp [TensorProduct.sub_tmul]

/-- Structural lemma: `⁅f ⊗ g, 1 ⊗ k⁆ = f ⊗ ⁅g, k⁆`. -/
theorem map_comm_lTensor {M₁ M₂ : Type*} [AddCommGroup M₁] [Module K M₁] [AddCommGroup M₂]
    [Module K M₂] (f : Module.End K M₁) (g k : Module.End K M₂) :
    (TensorProduct.map f g : Module.End K (M₁ ⊗[K] M₂)) * LinearMap.lTensor M₁ k -
      LinearMap.lTensor M₁ k * TensorProduct.map f g = TensorProduct.map f (g * k - k * g) := by
  refine TensorProduct.ext' fun m v => ?_
  simp [TensorProduct.tmul_sub]

/-- Structural lemma: `e_kl e_m = δ_lm e_k`. -/
theorem toLin'_single (k l m : Fin N) :
    Matrix.toLin' (Matrix.single k l (1 : K)) (Pi.single m 1) =
      (if l = m then (1 : K) else 0) • Pi.single k 1 := by
  ext r
  by_cases h : l = m <;> simp [h, Matrix.mulVec, dotProduct, Matrix.single_apply, Pi.single_apply,
    eq_comm]

/-- The flip of `V ⊗ V`. -/
noncomputable def flipV : Module.End K (PiTensorProduct K fun _ : Fin 2 => Fin N → K) :=
  (PiTensorProduct.reindex K (fun _ : Fin 2 => Fin N → K) (Equiv.swap 0 1)).toLinearMap

/-- Structural lemma: the flip is an involution. -/
theorem flipV_mul_self : flipV K (N := N) * flipV K = 1 := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [flipV, PiTensorProduct.reindex_tprod]

/-- `x ↦ x_t` as a `K`-linear map `gl_N → End(V^{⊗d})`. -/
noncomputable def factorLin (t : Fin d) :
    Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K (PiTensorProduct K fun _ : Fin d => Fin N → K) :=
  ((PiTensorProduct.mapMultilinear K (fun _ : Fin d => Fin N → K)
    (fun _ : Fin d => Fin N → K)).toLinearMap (fun _ => LinearMap.id) t).comp
    (Matrix.toLin' (R := K) (n := Fin N)).toLinearMap

/-- `x ↦ x ⊗ 1` as a `K`-linear map `gl_N → End(P)`. -/
noncomputable def actLin : Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K P :=
  (Algebra.lsmul K K P).toLinearMap.comp (ι K).toLinearMap

/-- Structural lemma: `x ↦ x ⊗ 1` is a Lie map. -/
theorem actLin_lie (x y : Matrix (Fin N) (Fin N) K) :
    actLin K P (x * y - y * x) = actLin K P x * actLin K P y - actLin K P y * actLin K P x := by
  have h := (ι K (L := Matrix (Fin N) (Fin N) K)).map_lie x y
  simp only [Ring.lie_def] at h
  simp [actLin, h]

end Linear

end UniversalEnvelopingAlgebra.PrepWitness

namespace UniversalEnvelopingAlgebra.PrepWitness

variable (K : Type u) [Field K]

section Operators

variable {N d : ℕ} (P : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))

/-- Structural lemma: `factorLin` is `glFactorMap`. -/
theorem factorLin_apply (t : Fin d) (x : Matrix (Fin N) (Fin N) K) :
    factorLin K t x = glFactorMap K N d t x := by
  change PiTensorProduct.map _ = PiTensorProduct.map _
  congr 1
  funext s
  simp [Function.update_apply]

/-- `(y, z) ↦ y ⊗ z_a` on `P ⊗ V^{⊗d}`. -/
noncomputable def casimirBilin (a : Fin d) :
    Matrix (Fin N) (Fin N) K →ₗ[K] Matrix (Fin N) (Fin N) K →ₗ[K]
      Module.End K (glTensorSpace K N d P) :=
  (TensorProduct.mapBilinear (RingHom.id K) P (PiTensorProduct K fun _ : Fin d => Fin N → K) P
    (PiTensorProduct K fun _ : Fin d => Fin N → K)).compl₁₂ (actLin K P) (factorLin K a)

/-- Structural lemma: `casimirBilin` on a pair of matrices. -/
theorem casimirBilin_apply (a : Fin d) (y z : Matrix (Fin N) (Fin N) K) :
    casimirBilin K P a y z =
      TensorProduct.map (Algebra.lsmul K K P (ι K y)) (glFactorMap K N d a z) := by
  simp only [casimirBilin, LinearMap.compl₁₂_apply, TensorProduct.mapBilinear_apply,
    factorLin_apply]
  rfl

/-- Structural lemma: `⁅z_a, Σ_t x_t⁆ = ⁅z, x⁆_a`. -/
theorem factor_lie_sum (a : Fin d) (z x : Matrix (Fin N) (Fin N) K) :
    glFactorMap K N d a z * (∑ t : Fin d, glFactorMap K N d t x) -
      (∑ t : Fin d, glFactorMap K N d t x) * glFactorMap K N d a z =
      glFactorMap K N d a (z * x - x * z) := by
  refine (mul_sum_sub_sum_mul (fun t => glFactorMap K N d t x) _ a
    fun t ht => (glFactorMap_commute K N d ht x z).symm).trans ?_
  rw [← glFactorMap_mul, ← glFactorMap_mul, ← factorLin_apply, ← factorLin_apply,
    ← factorLin_apply, map_sub]

/-- Structural lemma: `⁅y ⊗ z_a, x ⊗ 1 + Σ_t x_t⁆ = ⁅y, x⁆ ⊗ z_a + y ⊗ ⁅z, x⁆_a`. -/
theorem comm_casimirBilin (a : Fin d) (y z x : Matrix (Fin N) (Fin N) K) :
    casimirBilin K P a y z * glTensorAction K N d P x -
      glTensorAction K N d P x * casimirBilin K P a y z =
      casimirBilin K P a (y * x - x * y) z + casimirBilin K P a y (z * x - x * z) := by
  rw [glTensorAction, mul_add, add_mul, add_sub_add_comm, casimirBilin_apply, casimirBilin_apply,
    casimirBilin_apply, map_comm_rTensor, map_comm_lTensor]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact congrArg₂ TensorProduct.map (actLin_lie K P y x).symm rfl
  · exact congrArg (TensorProduct.map _) (factor_lie_sum K a z x)

/-- The Casimir tensor `Ω_{0a}` commutes with the diagonal `gl_N`-action on `P ⊗ V^{⊗d}`.
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem glTensorCasimir_commute (a : Fin d) (x : Matrix (Fin N) (Fin N) K) :
    Commute (glTensorCasimir K N d P a) (glTensorAction K N d P x) := by
  have hΩ : glTensorCasimir K N d P a = ∑ i : Fin N, ∑ j : Fin N,
      casimirBilin K P a (Matrix.single i j 1) (Matrix.single j i 1) := by
    simp only [casimirBilin_apply]; rfl
  rw [hΩ]
  exact commute_sum_sum _ _ _ _ _ (fun i j => comm_casimirBilin K P a _ _ x)
    (casimir_sum_zero (casimirBilin K P a) x)

end Operators

section Flip

variable {N : ℕ}

/-- Structural lemma: the flip carries the first copy of `V` to the second. -/
theorem flipV_factor (z : Matrix (Fin N) (Fin N) K) :
    flipV K * glFactorMap K N 2 0 z = glFactorMap K N 2 1 z * flipV K := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [flipV, glFactorMap, PiTensorProduct.reindex_tprod]
  congr 1; funext i; fin_cases i <;> simp

/-- Structural lemma: `e_kl ⊗ e_lk` on a basis tensor of `V ⊗ V`. -/
theorem factor_factor_tprod (k l : Fin N) (v : Fin 2 → Fin N) :
    (glFactorMap K N 2 0 (Matrix.single k l 1) * glFactorMap K N 2 1 (Matrix.single l k 1))
      (PiTensorProduct.tprod K fun i => Pi.single (v i) (1 : K)) =
      (if l = v 0 then (if k = v 1 then (1 : K) else 0) else 0) •
        PiTensorProduct.tprod K ![Pi.single k (1 : K), Pi.single l 1] := by
  have hf : (fun i : Fin 2 => (if i = 0 then Matrix.toLin' (Matrix.single k l (1 : K))
      else LinearMap.id) ((if i = 1 then Matrix.toLin' (Matrix.single l k (1 : K))
      else LinearMap.id) (Pi.single (v i) 1))) = fun i =>
      (![if l = v 0 then (1 : K) else 0, if k = v 1 then (1 : K) else 0] i) •
        (![Pi.single k (1 : K), Pi.single l 1] i) := by
    funext i; fin_cases i
    · simpa using toLin'_single K k l (v 0)
    · simpa using toLin'_single K l k (v 1)
  simp only [glFactorMap, Module.End.mul_apply, PiTensorProduct.map_tprod]
  rw [hf, MultilinearMap.map_smul_univ, Fin.prod_univ_two]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, mul_ite,
    mul_one, mul_zero, ite_smul, one_smul, zero_smul]
  split_ifs <;> rfl

/-- Structural lemma: the flip is `Σ_{k,l} e_kl ⊗ e_lk`. -/
theorem flipV_eq_sum : flipV K (N := N) = ∑ k : Fin N, ∑ l : Fin N,
    glFactorMap K N 2 0 (Matrix.single k l 1) * glFactorMap K N 2 1 (Matrix.single l k 1) := by
  refine PiTensorProduct.ext (Module.Basis.ext_multilinear (fun _ => Pi.basisFun K (Fin N))
    fun v => ?_)
  simp only [LinearMap.compMultilinearMap_apply, Pi.basisFun_apply, LinearMap.sum_apply,
    factor_factor_tprod, ite_smul, zero_smul, one_smul]
  simp [flipV, PiTensorProduct.reindex_tprod]
  congr 1; funext i; fin_cases i <;> rfl

/-- Structural lemma: the flip carries the second copy of `V` to the first. -/
theorem flipV_factor' (z : Matrix (Fin N) (Fin N) K) :
    flipV K * glFactorMap K N 2 1 z = glFactorMap K N 2 0 z * flipV K := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp [flipV, glFactorMap, PiTensorProduct.reindex_tprod]
  congr 1; funext i; fin_cases i <;> simp

end Flip

section ActionTwo

variable {N : ℕ} (P : ModuleCat.{u} (UniversalEnvelopingAlgebra K (Matrix (Fin N) (Fin N) K)))

/-- `y ↦ y ⊗ 1` on `P ⊗ V ⊗ V`. -/
noncomputable def aOp : Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K (glTensorSpace K N 2 P) :=
  LinearMap.rTensorHom (PiTensorProduct K fun _ : Fin 2 => Fin N → K) ∘ₗ actLin K P

/-- `z ↦ z_a` on `P ⊗ V ⊗ V`. -/
noncomputable def zOp (a : Fin 2) :
    Matrix (Fin N) (Fin N) K →ₗ[K] Module.End K (glTensorSpace K N 2 P) :=
  LinearMap.lTensorHom P ∘ₗ factorLin K a

/-- The flip of the two copies of `V` on `P ⊗ V ⊗ V`. -/
noncomputable def sOp : Module.End K (glTensorSpace K N 2 P) := LinearMap.lTensor P (flipV K)

/-- Structural lemma: `aOp` on a matrix. -/
theorem aOp_apply (y : Matrix (Fin N) (Fin N) K) :
    aOp K P y = TensorProduct.map (Algebra.lsmul K K P (ι K y)) LinearMap.id := rfl

/-- Structural lemma: `zOp` on a matrix. -/
theorem zOp_apply (a : Fin 2) (z : Matrix (Fin N) (Fin N) K) :
    zOp K P a z = LinearMap.lTensor P (glFactorMap K N 2 a z) := by
  simp [zOp, factorLin_apply]

/-- Structural lemma: `y ⊗ 1` commutes with `1 ⊗ g`. -/
theorem aOp_commute_lTensor (y : Matrix (Fin N) (Fin N) K)
    (g : Module.End K (PiTensorProduct K fun _ : Fin 2 => Fin N → K)) :
    Commute (aOp K P y) (LinearMap.lTensor P g) :=
  TensorProduct.ext' fun _ _ => by simp [aOp_apply]

/-- Structural lemma: `y ⊗ 1` commutes with the flip. -/
theorem aOp_commute_sOp (y : Matrix (Fin N) (Fin N) K) : Commute (aOp K P y) (sOp K P) :=
  aOp_commute_lTensor K P y (flipV K)

/-- Structural lemma: `y ↦ y ⊗ 1` is a Lie map. -/
theorem aOp_lie (y x : Matrix (Fin N) (Fin N) K) :
    aOp K P y * aOp K P x - aOp K P x * aOp K P y = aOp K P (y * x - x * y) := by
  rw [show aOp K P (y * x - x * y) = LinearMap.rTensor _ (actLin K P (y * x - x * y)) from rfl,
    actLin_lie, LinearMap.rTensor_sub, LinearMap.rTensor_mul, LinearMap.rTensor_mul]
  rfl

/-- Structural lemma: `z ↦ z_0` is multiplicative. -/
theorem zOp_mul (z w : Matrix (Fin N) (Fin N) K) :
    zOp K P 0 (z * w) = zOp K P 0 z * zOp K P 0 w := by
  rw [zOp_apply, zOp_apply, zOp_apply, glFactorMap_mul, LinearMap.lTensor_mul]

/-- Structural lemma: the two copies of `V` are acted on independently. -/
theorem zOp_commute (z w : Matrix (Fin N) (Fin N) K) : Commute (zOp K P 0 z) (zOp K P 1 w) := by
  change _ * _ = _ * _
  rw [zOp_apply, zOp_apply, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul,
    glFactorMap_commute K N 2 (Fin.ne_of_val_ne Nat.zero_ne_one)]

/-- Structural lemma: `Ω_{0a} = Σ_{i,j} e_ij ⊗ (e_ji)_a`. -/
theorem casimir_eq_sum (a : Fin 2) : glTensorCasimir K N 2 P a =
    ∑ i : Fin N, ∑ j : Fin N, aOp K P (Matrix.single i j 1) * zOp K P a (Matrix.single j i 1) :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    TensorProduct.ext' fun _ _ => by simp [aOp_apply, zOp_apply]

/-- Structural lemma: the flip is `Σ_{k,l} (e_kl)_0 (e_lk)_1`. -/
theorem sOp_eq_sum : sOp K P =
    ∑ k : Fin N, ∑ l : Fin N,
      zOp K P 0 (Matrix.single k l 1) * zOp K P 1 (Matrix.single l k 1) := by
  refine TensorProduct.ext' fun p v => ?_
  rw [sOp, flipV_eq_sum]
  simp [zOp_apply, TensorProduct.tmul_sum]

/-- Structural lemma: the flip is an involution on `P ⊗ V ⊗ V`. -/
theorem sOp_mul_self : sOp K P * sOp K P = 1 := by
  rw [sOp, ← LinearMap.lTensor_mul, flipV_mul_self]
  exact LinearMap.lTensor_id _ _

/-- Structural lemma: `s z_0 = z_1 s`. -/
theorem sOp_zOp_zero (z : Matrix (Fin N) (Fin N) K) :
    sOp K P * zOp K P 0 z = zOp K P 1 z * sOp K P := by
  rw [sOp, zOp_apply, zOp_apply, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, flipV_factor]

/-- Structural lemma: `s z_1 = z_0 s`. -/
theorem sOp_zOp_one (z : Matrix (Fin N) (Fin N) K) :
    sOp K P * zOp K P 1 z = zOp K P 0 z * sOp K P := by
  rw [sOp, zOp_apply, zOp_apply, ← LinearMap.lTensor_mul, ← LinearMap.lTensor_mul, flipV_factor']

/-- Structural lemma: the diagonal action on `P ⊗ V ⊗ V`. -/
theorem glTensorAction_two (x : Matrix (Fin N) (Fin N) K) :
    glTensorAction K N 2 P x = aOp K P x + (zOp K P 0 x + zOp K P 1 x) :=
  TensorProduct.ext' fun _ _ => by
    simp [glTensorAction, aOp_apply, zOp_apply, Fin.sum_univ_two]

/-- `Ω_{01}` and `Ω_{02} + (12)` commute (the relation `X_1 X_2 = X_2 X_1`).
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
theorem casimir_commute_two :
    Commute (glTensorCasimir K N 2 P 0) (glTensorCasimir K N 2 P 1 + sOp K P) := by
  rw [casimir_eq_sum, casimir_eq_sum, sOp_eq_sum]
  exact casimir_flip_commute (aOp K P) (zOp K P 0) (zOp K P 1)
    (fun y z => by rw [zOp_apply]; exact aOp_commute_lTensor K P y _)
    (fun y z => by rw [zOp_apply]; exact aOp_commute_lTensor K P y _)
    (zOp_commute K P) (aOp_lie K P) (zOp_mul K P)

/-- Structural lemma: `s Ω_{01} = Ω_{02} s`. -/
theorem sOp_casimir_zero :
    sOp K P * glTensorCasimir K N 2 P 0 = glTensorCasimir K N 2 P 1 * sOp K P := by
  rw [casimir_eq_sum, casimir_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, (aOp_commute_sOp K P _).symm.eq, mul_assoc, sOp_zOp_zero,
    ← mul_assoc]

/-- Structural lemma: `s Ω_{02} = Ω_{01} s`. -/
theorem sOp_casimir_one :
    sOp K P * glTensorCasimir K N 2 P 1 = glTensorCasimir K N 2 P 0 * sOp K P := by
  rw [casimir_eq_sum, casimir_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc, (aOp_commute_sOp K P _).symm.eq, mul_assoc, sOp_zOp_one,
    ← mul_assoc]

/-- Structural lemma: the flip is a `gl_N`-map. -/
theorem sOp_commute_action (x : Matrix (Fin N) (Fin N) K) :
    Commute (sOp K P) (glTensorAction K N 2 P x) := by
  rw [glTensorAction_two]
  refine Commute.add_right (aOp_commute_lTensor K P x (flipV K)).symm ?_
  change _ * _ = _ * _
  rw [mul_add, add_mul, sOp_zOp_zero, sOp_zOp_one, add_comm]

/-- Structural lemma: the left strand of `T_1` in `H_2`. -/
theorem lft_zero : QuiverHecke.lft (⟨0, Nat.zero_lt_one⟩ : Fin (2 - 1)) = 0 := rfl

/-- Structural lemma: the right strand of `T_1` in `H_2`. -/
theorem rgt_zero : QuiverHecke.rgt (⟨0, Nat.zero_lt_one⟩ : Fin (2 - 1)) = 1 := rfl

/-- Structural lemma: `T_1` in `H_2` is the transposition `(12)`. -/
theorem sw_zero : QuiverHecke.sw (⟨0, Nat.zero_lt_one⟩ : Fin (2 - 1)) = Equiv.swap 0 1 := rfl

/-- The generators of `H_2`: `X_1 ↦ Ω_{01}`, `X_2 ↦ Ω_{02} + (12)`, `T_1 ↦ (12)`. -/
noncomputable def casimirGenTwo :
    DegenerateAffineHecke.Gen 2 → Module.End K (glTensorSpace K N 2 P)
  | .x a => ![glTensorCasimir K N 2 P 0, glTensorCasimir K N 2 P 1 + sOp K P] a
  | .t _ => sOp K P

/-- `H_2 → End(P ⊗ V ⊗ V)`: `X_1 ↦ Ω_{01}`, `X_2 ↦ Ω_{02} + (12)`, `T_1 ↦ (12)`. -/
noncomputable def heckeTwoAlgHom :
    DegenerateAffineHecke K 2 →ₐ[K] Module.End K (glTensorSpace K N 2 P) :=
  RingQuot.liftAlgHom K ⟨FreeAlgebra.lift K (casimirGenTwo K P), fun _ _ h => by
    cases h with
    | sq i => simp [casimirGenTwo, sOp_mul_self]
    | far i j h => exact absurd h (by have := i.2; have := j.2; omega)
    | braid i j h => exact absurd h (by have := i.2; have := j.2; omega)
    | comm a b =>
      simp only [map_mul, FreeAlgebra.lift_ι_apply]
      fin_cases a <;> fin_cases b
      · rfl
      · exact (casimir_commute_two K P).eq
      · exact (casimir_commute_two K P).eq.symm
      · rfl
    | mixed i a =>
      obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
      rw [sw_zero, lft_zero, rgt_zero]
      simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply]
      fin_cases a
      · simp [casimirGenTwo, sOp_casimir_zero, add_mul, sOp_mul_self]
      · simp [casimirGenTwo, sOp_casimir_one, mul_add, sOp_mul_self]⟩

/-- The action of `H_2` on `P ⊗ V ⊗ V` by `gl_N`-maps, for any `U(gl_N)`-module `P`.
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
noncomputable def heckeTwoAction : DegenerateAffineHeckeAction K N 2 P where
  toAlgHom := heckeTwoAlgHom K P
  map_T i := by
    obtain rfl : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp i.2)
    rw [DegenerateAffineHecke.T, heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  map_X a ha := by
    obtain rfl : a = 0 := Fin.ext ha
    rw [DegenerateAffineHecke.X, heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply,
      FreeAlgebra.lift_ι_apply]
    rfl
  commute h x := by
    obtain ⟨f, rfl⟩ := RingQuot.mkAlgHom_surjective K _ h
    rw [heckeTwoAlgHom, RingQuot.liftAlgHom_mkAlgHom_apply]
    induction f using FreeAlgebra.induction with
    | grade0 r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_left r _
    | grade1 g =>
      rw [FreeAlgebra.lift_ι_apply]
      cases g with
      | x a =>
        fin_cases a
        · exact glTensorCasimir_commute K P 0 x
        · exact (glTensorCasimir_commute K P 1 x).add_left (sOp_commute_action K P x)
      | t i => exact sOp_commute_action K P x
    | mul a b ha hb => rw [map_mul]; exact ha.mul_left hb
    | add a b ha hb => rw [map_add]; exact ha.add_left hb

end ActionTwo

end UniversalEnvelopingAlgebra.PrepWitness

namespace Pyramid

/-- Webster's action of `H_2` by `gl_2`-maps on `P ⊗ V ⊗ V`, `V = ℚ²`: `T_1` swaps the two copies
of `V`, `X_1 ↦ Ω_{01}`, `X_2 ↦ Ω_{02} + (12)`, for `P = M^p(1,1)` the ground-state parabolic Verma
module of `π = (1,1)` (`𝔭 = 𝔟`), the module of Theorem 9.5 (Webster, *Knot invariants and higher
representation theory*, §9.1, p. 88).
Catalogue: qt-con-the-daha-action-on-p-v-d. -/
noncomputable def groundStateHeckeAction_prepWitness :
    UniversalEnvelopingAlgebra.DegenerateAffineHeckeAction ℚ 2 2
      (UniversalEnvelopingAlgebra.glParabolicVerma ℚ 2 [1, 1] (groundState [1, 1])) :=
  UniversalEnvelopingAlgebra.PrepWitness.heckeTwoAction ℚ _

end Pyramid

namespace UniversalEnvelopingAlgebra

/-- Rules out twisting the target action by the antipode `x ↦ -x`: on the natural module `ℚ¹` of
`gl_1`, `p ⊗ c ↦ c • p` is a `gl_1`-map `ℚ¹ ⊗ ℚ → ℚ¹`; under the twist it would need
`x • p = -x • p`, false at `x = 1`, `p = 1`.
Catalogue: qt-con-the-functor-hom-gln-p-v-d-op-h-mod. -/
theorem glHomSpace_zero_rid_natural :
    (TensorProduct.rid ℚ (glNaturalModule ℚ 1) ∘ₗ LinearMap.lTensor (glNaturalModule ℚ 1)
      (PiTensorProduct.isEmptyEquiv (Fin 0)).toLinearMap) ∈
        glHomSpace ℚ 1 0 (glNaturalModule ℚ 1) (glNaturalModule ℚ 1) :=
  glHomSpace_zero_rid ℚ 1 _

end UniversalEnvelopingAlgebra
