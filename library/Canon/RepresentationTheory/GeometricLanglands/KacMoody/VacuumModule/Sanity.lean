import Canon.RepresentationTheory.GeometricLanglands.KacMoody.VacuumModule
import Canon.RepresentationTheory.GeometricLanglands.KacMoody.Induction

open scoped TensorProduct DirectSum

noncomputable section

namespace Matrix.CartanMatrixSanity

/-- `[[2,-1],[-1,2]]` (type `A₂`, `sl₃`) is a symmetrizable generalized Cartan matrix.
Catalogue: rt-def-cartan-matrix-2. -/
theorem cartan_A2 :
    (!![(2 : ℤ), -1; -1, 2]).IsGeneralizedCartan ∧ (!![(2 : ℤ), -1; -1, 2]).IsSymmetrizable :=
  ⟨⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩,
    ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩⟩

/-- The non-symmetric `G₂` matrix `[[2,-3],[-1,2]]` is a symmetrizable generalized Cartan
matrix (`d = (1, 3)`).
Catalogue: rt-def-cartan-matrix-2. -/
theorem cartan_G2 :
    (!![(2 : ℤ), -3; -1, 2]).IsGeneralizedCartan ∧ (!![(2 : ℤ), -3; -1, 2]).IsSymmetrizable :=
  ⟨⟨fun i ↦ by fin_cases i <;> simp, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩,
    ⟨![1, 3], fun i ↦ by fin_cases i <;> simp, fun i j ↦ by fin_cases i <;> fin_cases j <;> simp⟩⟩

/-- Non-instance: a generalized Cartan matrix with `a₁₂a₂₃a₃₁ ≠ a₂₁a₃₂a₁₃` is not symmetrizable.
Catalogue: rt-def-cartan-matrix-2. -/
theorem not_nonSymmetrizable :
    ¬ ((!![(2 : ℤ), -1, -1; -2, 2, -1; -1, -1, 2]).IsGeneralizedCartan ∧
      (!![(2 : ℤ), -1, -1; -2, 2, -1; -1, -1, 2]).IsSymmetrizable) := by
  rintro ⟨-, d, hd, h⟩
  have h01 := h 0 1
  have h02 := h 0 2
  have h12 := h 1 2
  have := hd 0
  simp at h01 h02 h12
  omega

/-- Non-instance: the zero pattern must be symmetric.
Catalogue: rt-def-cartan-matrix-2. -/
theorem not_asymmetricZero :
    ¬ ((!![(2 : ℤ), -1; 0, 2]).IsGeneralizedCartan ∧ (!![(2 : ℤ), -1; 0, 2]).IsSymmetrizable) := by
  rintro ⟨h, -⟩
  simpa using (h.eq_zero_iff 1 0).1 (by simp)

/-- Degenerate (`l = 0`): the empty matrix is a symmetrizable generalized Cartan matrix
(vacuously; accepted by design, no rank condition).
Catalogue: rt-def-cartan-matrix-2. -/
theorem cartan_fin0 (A : Matrix (Fin 0) (Fin 0) ℤ) : A.IsGeneralizedCartan ∧ A.IsSymmetrizable :=
  ⟨⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩,
    ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun i ↦ i.elim0⟩⟩

end Matrix.CartanMatrixSanity

namespace LieAlgebra.ProfiniteStructure

/-- A module on which some `𝔥_i` acts by zero is discrete.
Catalogue: rt-def-discrete-module. -/
theorem isDiscreteModule_of_ideal_acts_trivially {k h ι V : Type*} [Field k] [LieRing h]
    [LieAlgebra k h] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] [AddCommGroup V]
    [LieRingModule h V] (P : ProfiniteStructure k h ι) (i : ι)
    (hi : ∀ x ∈ P.ideal i, ∀ v : V, ⁅x, v⁆ = 0) : P.IsDiscreteModule V :=
  fun v ↦ ⟨i, fun x hx ↦ hi x hx v⟩

/-- On a `U(𝔥)`-module `M`, seen as a Lie-ring module along `ι : 𝔥 → U(𝔥)`, `IsDiscreteModule` is
the condition defining Canon's `ProfiniteStructure.moduleCat`.
Catalogue: rt-def-discrete-module. -/
theorem isDiscreteModule_iff_moduleCat {k h ι : Type*} [Field k] [LieRing h] [LieAlgebra k h]
    [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι] (P : ProfiniteStructure k h ι)
    (M : ModuleCat (UniversalEnvelopingAlgebra k h)) :
    letI := LieRing.ofAssociativeRing (A := UniversalEnvelopingAlgebra k h)
    letI := LieRingModule.ofAssociativeModule (A := UniversalEnvelopingAlgebra k h) (M := M)
    letI := LieRingModule.compLieHom M (UniversalEnvelopingAlgebra.ι k (L := h))
    P.IsDiscreteModule M ↔ P.moduleCat M :=
  Iff.rfl

/-- Degenerate: if every open ideal is all of `𝔥`, separation forces `𝔥 = 0`, and then every
module is discrete.
Catalogue: rt-def-discrete-module. -/
theorem subsingleton_and_isDiscreteModule_of_ideal_eq_top {k h ι : Type*} [Field k] [LieRing h]
    [LieAlgebra k h] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
    (P : ProfiniteStructure k h ι) (hP : ∀ i, P.ideal i = ⊤) :
    Subsingleton h ∧ ∀ (V : Type) [AddCommGroup V] [LieRingModule h V], P.IsDiscreteModule V := by
  have hh : Subsingleton h := by
    refine ⟨fun x y ↦ ?_⟩
    have h0 : ∀ z : h, z = 0 := fun z ↦ by
      have hz : z ∈ ⨅ i, P.ideal i :=
        (LieSubmodule.mem_iInf _).2 fun i ↦ hP i ▸ LieSubmodule.mem_top z
      rwa [P.iInf_eq_bot, LieSubmodule.mem_bot] at hz
    rw [h0 x, h0 y]
  refine ⟨hh, fun V _ _ v ↦ ⟨Classical.arbitrary ι, fun x _ ↦ ?_⟩⟩
  rw [Subsingleton.elim x 0, zero_lie]

section Seq

variable (k : Type) [Field k]

attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

/-- `𝔥_n = {x | x m = 0 for m < n}` in the abelian `𝔥 = kᴺ`. -/
def seqIdeal (n : ℕ) : LieIdeal k (ℕ → k) where
  carrier := {x | ∀ m < n, x m = 0}
  add_mem' {x y} hx hy m hm := by simp [hx m hm, hy m hm]
  zero_mem' _ _ := rfl
  smul_mem' c x hx m hm := by simp [hx m hm]
  lie_mem {x y} hy m hm := by simp [Ring.lie_def, hy m hm]

/-- Membership in `𝔥_n`. -/
theorem mem_seqIdeal {n : ℕ} {x : ℕ → k} : x ∈ seqIdeal k n ↔ ∀ m < n, x m = 0 := Iff.rfl

/-- `kᴺ = lim kⁿ`, profinite-dimensional, indexed by `ℕ` with its order. -/
def seqProfinite : ProfiniteStructure k (ℕ → k) ℕ where
  ideal := seqIdeal k
  antitone i j hij x hx := (mem_seqIdeal k).2 fun m hm ↦ (mem_seqIdeal k).1 hx m (by omega)
  finiteCodim n := by
    change FiniteDimensional k ((ℕ → k) ⧸ (seqIdeal k n).toSubmodule)
    let f : (Fin n → k) →ₗ[k] (ℕ → k) :=
      LinearMap.pi fun m ↦ if h : m < n then LinearMap.proj ⟨m, h⟩ else 0
    refine Module.Finite.of_surjective ((seqIdeal k n).toSubmodule.mkQ ∘ₗ f) fun q ↦ ?_
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    refine ⟨fun j ↦ x j, ?_⟩
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact (mem_seqIdeal k).2 fun m hm ↦ by simp [f, hm]
  iInf_eq_bot := (LieSubmodule.eq_bot_iff _).2 fun x hx ↦ funext fun m ↦
    (mem_seqIdeal k).1 ((LieSubmodule.mem_iInf _).1 hx (m + 1)) m (Nat.lt_succ_self m)
  complete x hx := ⟨fun m ↦ x (m + 1) m, fun i ↦ (mem_seqIdeal k).2 fun m hm ↦ by
    have h := (mem_seqIdeal k).1 (hx (m + 1) i (by omega)) m (by omega)
    simp only [Pi.sub_apply, sub_eq_zero] at h ⊢
    exact h.symm⟩

/-- The profinite-dimensional abelian Lie algebra `𝔤𝔩₁[[t]] = ℚ[[t]] = lim ℚ[t]/tⁿ` (the arc
algebra `𝔤[[t]]` of `𝔤 = 𝔤𝔩₁`; `Σ aₘ tᵐ ↔ (aₘ)ₘ`, open ideals `tⁿ ℚ[[t]]`).
Catalogue: rt-def-discrete-module. -/
def powerSeriesRat : ProfiniteStructure ℚ (ℕ → ℚ) ℕ := seqProfinite ℚ

/-- `kᴺ` as a `kᴺ`-module by pointwise multiplication. -/
def Seq : Type := ℕ → k

instance : AddCommGroup (Seq k) := inferInstanceAs (AddCommGroup (ℕ → k))

instance : Module k (Seq k) := inferInstanceAs (Module k (ℕ → k))

instance : LieRingModule (ℕ → k) (Seq k) where
  bracket x v := fun m ↦ x m * (v : ℕ → k) m
  add_lie x y v := funext fun m ↦ add_mul (x m) (y m) ((v : ℕ → k) m)
  lie_add x v w := funext fun m ↦ mul_add (x m) ((v : ℕ → k) m) ((w : ℕ → k) m)
  leibniz_lie x y v := funext fun m ↦ by
    change x m * (y m * (v : ℕ → k) m) =
      (x * y - y * x) m * (v : ℕ → k) m + y m * (x m * (v : ℕ → k) m)
    simp only [Pi.sub_apply, Pi.mul_apply]
    ring

/-- The eventually-zero sequences, a submodule of `Seq k`. -/
def finSeq : LieSubmodule k (ℕ → k) (Seq k) where
  carrier := {v | ∃ N, ∀ m, N ≤ m → (v : ℕ → k) m = 0}
  add_mem' {a b} ha hb := by
    obtain ⟨N, hN⟩ := ha
    obtain ⟨N', hN'⟩ := hb
    exact ⟨max N N', fun m hm ↦ by
      change (a : ℕ → k) m + (b : ℕ → k) m = 0
      rw [hN m (by omega), hN' m (by omega), add_zero]⟩
  zero_mem' := ⟨0, fun _ _ ↦ rfl⟩
  smul_mem' c v hv := by
    obtain ⟨N, hN⟩ := hv
    exact ⟨N, fun m hm ↦ by change c * (v : ℕ → k) m = 0; rw [hN m hm, mul_zero]⟩
  lie_mem {x v} hv := by
    obtain ⟨N, hN⟩ := hv
    exact ⟨N, fun m hm ↦ by change x m * (v : ℕ → k) m = 0; rw [hN m hm, mul_zero]⟩

/-- Membership in the eventually-zero sequences. -/
theorem mem_finSeq {v : Seq k} : v ∈ finSeq k ↔ ∃ N, ∀ m, N ≤ m → (v : ℕ → k) m = 0 := Iff.rfl

/-- Non-instance: `kᴺ` acting on itself by multiplication is not discrete (the stabilizer of
`(1, 1, …)` is `0`, not open).
Catalogue: rt-def-discrete-module. -/
theorem seq_not_discrete : ¬ (seqProfinite k).IsDiscreteModule (Seq k) := by
  intro hV
  obtain ⟨i, hi⟩ := hV (show Seq k from fun _ ↦ 1)
  have h := congrFun (hi (fun m ↦ if i ≤ m then 1 else 0)
    ((mem_seqIdeal k).2 fun m hm ↦ if_neg (by omega))) i
  change (if i ≤ i then (1 : k) else 0) * 1 = 0 at h
  simp at h

/-- Eventually-zero sequences form a discrete module on which no single `𝔥_i` acts by zero:
openness is a condition on each stabilizer, not a uniform one.
Catalogue: rt-def-discrete-module. -/
theorem finSeq_discrete_not_uniform : (seqProfinite k).IsDiscreteModule (finSeq k) ∧
    ¬ ∃ i, ∀ x ∈ (seqProfinite k).ideal i, ∀ v : finSeq k, ⁅x, v⁆ = 0 := by
  refine ⟨fun v ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
  · obtain ⟨N, hN⟩ := (mem_finSeq k).1 v.2
    refine ⟨N, fun x hx ↦ Subtype.ext ?_⟩
    show (fun m ↦ x m * ((v : Seq k) : ℕ → k) m) = (0 : ℕ → k)
    funext m
    rcases lt_or_ge m N with hm | hm
    · rw [(mem_seqIdeal k).1 hx m hm, zero_mul]; rfl
    · rw [hN m hm, mul_zero]; rfl
  · have h := hi (fun m ↦ if i ≤ m then 1 else 0) ((mem_seqIdeal k).2 fun m hm ↦ if_neg (by omega))
      ⟨show Seq k from fun m ↦ if m = i then 1 else 0,
        (mem_finSeq k).2 ⟨i + 1, fun m hm ↦ if_neg (by omega)⟩⟩
    have h' := congrArg (fun v : finSeq k ↦ ((v : Seq k) : ℕ → k) i) h
    change (if i ≤ i then (1 : k) else 0) * (if i = i then 1 else 0) = 0 at h'
    simp at h'

end Seq

end LieAlgebra.ProfiniteStructure

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

variable {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The generator `1 ⊗ 1` of `M_univ` is killed by the positive nilradical `𝔫`.
Catalogue: rt-con-universal-verma-module. -/
theorem universalVerma_nilradical (x : L)
    (hx : x ∈ LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L))) :
    (ι K x : UniversalEnvelopingAlgebra K L) •
      (Submodule.Quotient.mk 1 : universalVerma H b) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  have := Submodule.subset_span (R := UniversalEnvelopingAlgebra K L)
    (Set.mem_range_self (f := fun y : LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L)) ↦
        ι K (y : L) - algebraMap K _ ((0 : LieCharacter K _) y)) ⟨x, hx⟩)
  simpa using this

/-- Specialisation: for `𝔟 ⊇ 𝔫` and a character `χ` of `𝔟` vanishing on `𝔫`, `M_univ` maps onto
the Verma module `U(𝔤) ⊗_{U(𝔟)} k_χ`, `[1] ↦ [1]` (e.g. `M_univ → M(λ)` for the Borel).
Catalogue: rt-con-universal-verma-module. -/
theorem universalVerma_specialise (𝔟 : LieSubalgebra K L)
    (h𝔟 : LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L)) ≤ 𝔟)
    (χ : LieCharacter K 𝔟)
    (hχ : ∀ x : 𝔟, (x : L) ∈ LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L)) → χ x = 0) :
    ∃ f : universalVerma H b →ₗ[UniversalEnvelopingAlgebra K L] inducedCharacterModule 𝔟 χ,
      Function.Surjective f ∧ f (Submodule.Quotient.mk 1) = Submodule.Quotient.mk 1 := by
  refine ⟨Submodule.mapQ _ _ LinearMap.id (Submodule.span_le.2 ?_), fun q ↦ ?_, rfl⟩
  · rintro _ ⟨y, rfl⟩
    refine Submodule.subset_span ⟨⟨y, h𝔟 y.2⟩, ?_⟩
    simp [hχ ⟨y, h𝔟 y.2⟩ y.2]
  · obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    exact ⟨Submodule.Quotient.mk u, rfl⟩

/-- `[𝔥, 𝔫] ⊆ 𝔫` for the span `𝔫` of the positive root spaces. -/
theorem lie_mem_positiveSpan (h : H) {y : L}
    (hy : y ∈ LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L))) :
    ⁅(h : L), y⁆ ∈ LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L)) := by
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem x hx =>
    apply LieSubalgebra.subset_lieSpan
    simp only [Set.mem_iUnion] at hx ⊢
    obtain ⟨i, hi, hx⟩ := hx
    refine ⟨i, hi, ?_⟩
    have h0 : (h : L) ∈ rootSpace H 0 := toLieSubmodule_le_rootSpace_zero K L H h.2
    simpa using lie_mem_genWeightSpace_of_mem_genWeightSpace h0 hx
  | zero => simp
  | add x y _ _ hx hy => simpa using add_mem hx hy
  | smul a x _ hx => simpa using LieSubalgebra.smul_mem _ a hx
  | lie x y hx' hy' hx hy =>
    rw [leibniz_lie]
    exact add_mem (LieSubalgebra.lie_mem _ hx hy') (LieSubalgebra.lie_mem _ hx' hy)

/-- `U(𝔥)` acts on `M_univ` by right multiplication: `[u] ↦ [u · h]`, `h ∈ 𝔥`, is a well-defined
`U(𝔤)`-endomorphism (as `[𝔥, 𝔫] ⊆ 𝔫`).
Catalogue: rt-con-universal-verma-module. -/
theorem universalVerma_rightMul (h : H) :
    ∃ f : universalVerma H b →ₗ[UniversalEnvelopingAlgebra K L] universalVerma H b,
      ∀ u : UniversalEnvelopingAlgebra K L,
        f (Submodule.Quotient.mk u) = Submodule.Quotient.mk (u * ι K (h : L)) := by
  refine ⟨Submodule.mapQ _ _ (LinearMap.toSpanSingleton _ _ (ι K (h : L)))
    (Submodule.span_le.2 ?_), fun u ↦ rfl⟩
  rintro _ ⟨y, rfl⟩
  simp only [LieHom.zero_apply, map_zero, sub_zero, SetLike.mem_coe, Submodule.mem_comap,
    LinearMap.toSpanSingleton_apply, smul_eq_mul]
  have hrel : ι K (y : L) * ι K (h : L) =
      ι K (h : L) * ι K (y : L) - ι K ⁅(h : L), (y : L)⁆ := by
    rw [LieHom.map_lie, Ring.lie_def]; abel
  rw [hrel]
  refine sub_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨y, by simp⟩))
    (Submodule.subset_span ⟨⟨_, lie_mem_positiveSpan H b h y.2⟩, by simp⟩)

/-- Degenerate (`𝔤 = 0`, no roots): `M_univ = U(0) = k`, `[1] ↦ 1`.
Catalogue: rt-con-universal-verma-module. -/
theorem universalVerma_subsingleton [Subsingleton L] :
    ∃ e : universalVerma H b ≃ₗ[K] K, e (Submodule.Quotient.mk 1) = 1 := by
  have hspan : Submodule.span (UniversalEnvelopingAlgebra K L) (Set.range fun y :
      LieSubalgebra.lieSpan K L
        (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L)) ↦
      ι K (y : L) - algebraMap K _ ((0 : LieCharacter K _) y)) = ⊥ := by
    refine Submodule.span_eq_bot.2 ?_
    rintro _ ⟨y, rfl⟩
    simp [Subsingleton.elim (y : L) 0]
  let ε : UniversalEnvelopingAlgebra K L →ₐ[K] K := lift K (0 : LieCharacter K L)
  have hid : (Algebra.ofId K (UniversalEnvelopingAlgebra K L)).comp ε = AlgHom.id K _ := by
    apply hom_ext
    refine LieHom.ext fun x ↦ ?_
    simp [Subsingleton.elim x 0]
  let eU : UniversalEnvelopingAlgebra K L ≃ₗ[K] K :=
    (LinearEquiv.ofBijective (Algebra.linearMap K (UniversalEnvelopingAlgebra K L))
      ⟨fun c d h ↦ by simpa [ε] using congrArg ε h, fun u ↦
        ⟨ε u, by simpa using DFunLike.congr_fun hid u⟩⟩).symm
  refine ⟨((Submodule.quotEquivOfEqBot _ hspan).restrictScalars K).trans eU, ?_⟩
  simp only [eU, LinearEquiv.trans_apply, LinearEquiv.restrictScalars_apply,
    LinearEquiv.symm_apply_eq]
  exact (map_one (algebraMap K (UniversalEnvelopingAlgebra K L))).symm

end LieAlgebra.IsKilling

namespace LieAlgebra

variable (k : Type) [Field k] [CharZero k]

/-- `κ_{0,c} = 0`: the critical form `-½ κ_𝔤` vanishes on an abelian Lie algebra.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem kacMoodyForm_abelian (g : Type) [LieRing g] [LieAlgebra k g] [FiniteDimensional k g]
    [IsLieAbelian g] : kacMoodyForm k g = 0 := by
  simp only [kacMoodyForm, killingForm, LieModule.traceForm_eq_zero_of_isTrivial, smul_zero]

variable {ι : Type} [Fintype ι] [DecidableEq ι] (m : ι → Type) [∀ i, LieRing (m i)]
  [∀ i, LieAlgebra k (m i)]

omit [CharZero k] in
/-- `Σᵢ κᵢ` restricts to `κᵢ` on the summand `𝔪ᵢ`.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem directSumForm_lof (κ : ∀ i, LinearMap.BilinForm k (m i)) (i : ι) (x y : m i) :
    directSumForm k m κ (DirectSum.lof k ι m i x) (DirectSum.lof k ι m i y) = κ i x y := by
  rw [directSumForm, LinearMap.sum_apply, LinearMap.sum_apply, Finset.sum_eq_single i]
  · simp [DirectSum.component.lof_self]
  · intro j _ hj
    simp [DirectSum.component.of, Ne.symm hj]
  · simp

omit [CharZero k] [DecidableEq ι] in
/-- `(Σᵢ κᵢ)(x, y) = Σᵢ κᵢ(xᵢ, yᵢ)`. -/
theorem directSumForm_apply (κ : ∀ i, LinearMap.BilinForm k (m i)) (x y : ⨁ i, m i) :
    directSumForm k m κ x y = ∑ i, κ i (x i) (y i) := by
  simp [directSumForm, LinearMap.sum_apply]
  rfl

omit [CharZero k] in
/-- Distinct summands are orthogonal for `Σᵢ κᵢ` (the orthogonal decomposition of `𝔪`).
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem directSumForm_lof_ne (κ : ∀ i, LinearMap.BilinForm k (m i)) {i j : ι} (hij : i ≠ j)
    (x : m i) (y : m j) :
    directSumForm k m κ (DirectSum.lof k ι m i x) (DirectSum.lof k ι m j y) = 0 := by
  rw [directSumForm_apply]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  by_cases hl : l = i
  · subst hl
    simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne j l y hij]
  · simp [DirectSum.lof_eq_of, DirectSum.of_eq_of_ne i l x hl]

omit [CharZero k] [DecidableEq ι] in
/-- `Σᵢ κᵢ` is symmetric when every `κᵢ` is.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem directSumForm_isSymm (κ : ∀ i, LinearMap.BilinForm k (m i)) (hκ : ∀ i, (κ i).IsSymm) :
    (directSumForm k m κ).IsSymm :=
  ⟨fun x y ↦ by
    simp only [directSumForm_apply]
    exact Finset.sum_congr rfl fun i _ ↦ (hκ i).eq (x i) (y i)⟩

omit [CharZero k] [DecidableEq ι] in
/-- `Σᵢ κᵢ` is invariant when every `κᵢ` is.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem directSumForm_lieInvariant (κ : ∀ i, LinearMap.BilinForm k (m i))
    (hκ : ∀ i, (κ i).lieInvariant (m i)) : (directSumForm k m κ).lieInvariant (⨁ i, m i) :=
  fun x y z ↦ by
    simp only [directSumForm_apply, DirectSum.bracket_apply, hκ _ (x _), Finset.sum_neg_distrib]

/-- The critical form `κ_c = -½ κ_𝔤` is invariant. -/
theorem kacMoodyForm_lieInvariant (g : Type) [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] : (kacMoodyForm k g).lieInvariant g := fun x y z ↦ by
  simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
    LieModule.traceForm_lieInvariant k g g x y z, smul_eq_mul, mul_neg, neg_neg]

/-- The critical form `κ_c = -½ κ_𝔤` is symmetric. -/
theorem kacMoodyForm_isSymm (g : Type) [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] : (kacMoodyForm k g).IsSymm := ⟨fun x y ↦ by
  simp only [kacMoodyForm, LinearMap.smul_apply, neg_smul, LinearMap.neg_apply,
    LieModule.traceForm_comm k g g x y, smul_eq_mul]⟩

omit [DecidableEq ι] in
/-- Constant loops `𝔪 ⊗ 1 ⊆ 𝔪[[t]]` kill the vacuum vector of `V_(κ)(𝔪)`.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem leviVacuumModule_vacuum (κ : ∀ i, LinearMap.BilinForm k (m i))
    (hκ : (directSumForm k m κ).lieInvariant (⨁ i, m i)) (hκs : (directSumForm k m κ).IsSymm)
    (u : formalLoopAlgebra k (⨁ i, m i)) (hu : u ∈ FormalLoopAlgebra.congruence k (⨁ i, m i) 0) :
    FormalAffineKacMoody.loop k (⨁ i, m i) (directSumForm k m κ) hκ hκs u •
      (Submodule.Quotient.mk 1 : leviVacuumModule k m κ hκ hκs) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨u, hu, rfl⟩

/-- Each summand's arc algebra `𝔪ᵢ[[t]]`, embedded in `𝔪[[t]]` through `𝔪ᵢ → ⊕ⱼ 𝔪ⱼ`, kills the
vacuum vector of `V_(κ)(𝔪)`.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem leviVacuumModule_lof_arc (κ : ∀ i, LinearMap.BilinForm k (m i))
    (hκ : (directSumForm k m κ).lieInvariant (⨁ i, m i)) (hκs : (directSumForm k m κ).IsSymm)
    (i : ι) (u : formalLoopAlgebra k (m i)) (hu : u ∈ FormalLoopAlgebra.congruence k (m i) 0) :
    FormalAffineKacMoody.loop k (⨁ i, m i) (directSumForm k m κ) hκ hκs
        ((DirectSum.lof k ι m i).lTensor _ u) •
      (Submodule.Quotient.mk 1 : leviVacuumModule k m κ hκ hκs) = 0 := by
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  obtain ⟨v, rfl⟩ := hu
  exact ⟨(DirectSum.lof k ι m i).lTensor _ v, by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      LinearMap.lTensor_comp_rTensor]⟩

omit [DecidableEq ι] in
/-- At the source's critical level `κᵢ = κ_{i,c} = kacMoodyForm k 𝔪ᵢ` the hypotheses of
`leviVacuumModule` hold, and `𝔪[[t]]` kills the vacuum vector of `V_(κ_c)(𝔪)`.
Catalogue: rt-con-critical-inner-products-kappa-i-c-m-i-affine-kac-moody-algeb. -/
theorem leviVacuumModule_critical [∀ i, FiniteDimensional k (m i)] :
    ∃ (hκ : (directSumForm k m fun i ↦ kacMoodyForm k (m i)).lieInvariant (⨁ i, m i))
      (hκs : (directSumForm k m fun i ↦ kacMoodyForm k (m i)).IsSymm),
      ∀ u ∈ FormalLoopAlgebra.congruence k (⨁ i, m i) 0,
        FormalAffineKacMoody.loop k (⨁ i, m i) _ hκ hκs u •
          (Submodule.Quotient.mk 1 : leviVacuumModule k m (fun i ↦ kacMoodyForm k (m i)) hκ hκs)
          = 0 := by
  refine ⟨directSumForm_lieInvariant k m _ fun i ↦ kacMoodyForm_lieInvariant k (m i),
    directSumForm_isSymm k m _ fun i ↦ kacMoodyForm_isSymm k (m i), fun u hu ↦ ?_⟩
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨u, hu, rfl⟩

/-- `V_κ(𝔤)_x` (Canon's `VacuumModule`): `𝔤[[t]]` kills the vacuum vector.
Catalogue: rt-con-vacuum-module-attached-point-curve. -/
theorem vacuumModule_arc (g : Type) [LieRing g] [LieAlgebra k g] (κ : LinearMap.BilinForm k g)
    (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) (u : formalLoopAlgebra k g)
    (hu : u ∈ FormalLoopAlgebra.congruence k g 0) :
    FormalAffineKacMoody.loop k g κ hκ hκs u • FormalAffineKacMoody.vacuum k g κ hκ hκs = 0 := by
  rw [FormalAffineKacMoody.vacuum, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  exact Submodule.subset_span ⟨u, hu, rfl⟩

/-- `V_κ(𝔤)_x` (Canon's `VacuumModule`): the central element `1 ∈ ĝ_κ` acts as the identity on
the vacuum vector (`U_κ(ĝ)`, not `U(ĝ_κ)`).
Catalogue: rt-con-vacuum-module-attached-point-curve. -/
theorem vacuumModule_one (g : Type) [LieRing g] [LieAlgebra k g] (κ : LinearMap.BilinForm k g)
    (hκ : κ.lieInvariant g) (hκs : κ.IsSymm) :
    NormalizedEnvelopingAlgebra.mk k (FormalAffineKacMoody.one k g κ hκ hκs)
        (UniversalEnvelopingAlgebra.ι k (FormalAffineKacMoody.one k g κ hκ hκs :
          FormalAffineKacMoody k g κ hκ hκs)) •
      FormalAffineKacMoody.vacuum k g κ hκ hκs = FormalAffineKacMoody.vacuum k g κ hκ hκs := by
  rw [show NormalizedEnvelopingAlgebra.mk k _ (UniversalEnvelopingAlgebra.ι k _) = 1 from
    (RingQuot.mkAlgHom_rel k ⟨rfl, rfl⟩).trans (map_one _), one_smul]

end LieAlgebra

namespace LieAlgebra.IsKilling

open LieModule UniversalEnvelopingAlgebra

/-- In `Ind M = U_κ(ĝ) ⊗_{U(𝔤[[t]] ⊕ k1)} M`, a loop `u ∈ 𝔤[[t]]` with `u(0)·m = 0` kills
`1 ⊗ m`. -/
theorem loop_smul_induced_mk {k g : Type} [Field k] [CharZero k] [LieRing g] [LieAlgebra k g]
    [FiniteDimensional k g] (κ : LinearMap.BilinForm k g) (hκ : κ.lieInvariant g)
    (hκs : κ.IsSymm) (M : Type) [AddCommGroup M] [Module (UniversalEnvelopingAlgebra k g) M]
    (u : formalLoopAlgebra k g) (hu : u ∈ FormalLoopAlgebra.congruence k g 0) (m : M)
    (hm : ι k (FormalLoopAlgebra.evalZero k g u) • m = 0) :
    FormalAffineKacMoody.loop k g κ hκ hκs u •
        (Submodule.Quotient.mk (1 ⊗ₜ m) : FormalAffineKacMoody.Induced k g κ hκ hκs M) = 0 := by
  have h : (Submodule.Quotient.mk (FormalAffineKacMoody.loop k g κ hκ hκs u ⊗ₜ m) :
      FormalAffineKacMoody.Induced k g κ hκ hκs M) =
      Submodule.Quotient.mk (1 ⊗ₜ (ι k (FormalLoopAlgebra.evalZero k g u) • m)) := by
    rw [Submodule.Quotient.eq]
    exact Submodule.subset_span (Or.inl ⟨u, hu, m, rfl⟩)
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one, h, hm,
    TensorProduct.tmul_zero, Submodule.Quotient.mk_zero]

variable {K L : Type} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [IsKilling K L]
  [FiniteDimensional K L] (H : LieSubalgebra K L) [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  (b : (rootSystem H).Base)

/-- The induced `ĝ_crit`-module `Ind M_univ = U_crit(ĝ) ⊗_{U(𝔤[[t]] ⊕ k1)} M_univ` (Canon's
`FormalAffineKacMoody.Induced` at `κ_c = kacMoodyForm`): a loop `u ∈ 𝔤[[t]]` with `u(0) ∈ 𝔫` kills
`1 ⊗ [1]`.
Catalogue: rt-con-universal-verma-module. -/
theorem universalVerma_induced_nilradical (u : formalLoopAlgebra K L)
    (hu : u ∈ FormalLoopAlgebra.congruence K L 0)
    (hu0 : FormalLoopAlgebra.evalZero K L u ∈ LieSubalgebra.lieSpan K L
      (⋃ (i : H.root) (_ : b.IsPos i), (rootSpace H (i.1 : H → K) : Set L))) :
    FormalAffineKacMoody.loop K L (kacMoodyForm K L) (kacMoodyForm_lieInvariant K L)
        (kacMoodyForm_isSymm K L) u •
      (Submodule.Quotient.mk (1 ⊗ₜ Submodule.Quotient.mk 1) :
        FormalAffineKacMoody.Induced K L (kacMoodyForm K L) (kacMoodyForm_lieInvariant K L)
          (kacMoodyForm_isSymm K L) (universalVerma H b)) = 0 :=
  loop_smul_induced_mk _ _ _ _ u hu _ (universalVerma_nilradical H b _ hu0)

end LieAlgebra.IsKilling

namespace LieAlgebra

open UniversalEnvelopingAlgebra

variable {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L] (l p : LieSubalgebra R L)
  (n : LieSubalgebra R l) (ψ : LieCharacter R n) (π : p →ₗ⁅R⁆ l) (μ : LieCharacter R l)

/-- Whittaker condition: `𝔫_-^L` acts on the generator of `W⁻_L` through `ψ_L`.
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
theorem leviWhittaker_generator (y : n) :
    (ι R (y : l) : UniversalEnvelopingAlgebra R l) •
      (Submodule.Quotient.mk 1 : leviWhittaker l n ψ) = ψ y • Submodule.Quotient.mk 1 := by
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
    Submodule.Quotient.eq, ← Algebra.algebraMap_eq_smul_one]
  exact Submodule.subset_span ⟨y, rfl⟩

/-- The kernel of `𝔭_L → 𝔩` (the nilradical) kills the generator of `MW_L`.
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
theorem vermaWhittaker_ker (q : p) (hq : π q = 0) :
    (ι R (q : L) : UniversalEnvelopingAlgebra R L) •
      (Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        (Submodule.Quotient.mk 1 : leviWhittaker l n ψ)) : vermaWhittaker l p n ψ π μ) = 0 := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Submodule.Quotient.mk_eq_zero]
  have := Submodule.subset_span (R := UniversalEnvelopingAlgebra R L)
    (Set.mem_range_self (f := fun q : p × leviWhittaker l n ψ ↦
      ι R (q.1 : L) ⊗ₜ[R] q.2 - (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        ((ι R (π q.1) + algebraMap R _ (μ (π q.1))) • q.2)) (q, Submodule.Quotient.mk 1))
  simpa [hq] using this

/-- `𝔭_L` acts on the generator of `MW_L` through `𝔩`, shifted by `μ`.
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
theorem vermaWhittaker_shift (q : p) (w : leviWhittaker l n ψ) :
    (ι R (q : L) : UniversalEnvelopingAlgebra R L) •
      (Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R] w) :
        vermaWhittaker l p n ψ π μ) =
      Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
        ((ι R (π q) + algebraMap R _ (μ (π q))) • w)) := by
  rw [← Submodule.Quotient.mk_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
    Submodule.Quotient.eq]
  exact Submodule.subset_span ⟨(q, w), rfl⟩

/-- A character `χ` of `𝔩` extending `ψ` gives `W⁻_L → R`, `[u] ↦ χ(u)`. -/
def leviWhittakerEval (χ : LieCharacter R l) (hχ : ∀ y : n, χ y = ψ y) :
    leviWhittaker l n ψ →ₗ[R] R :=
  ((Submodule.span (UniversalEnvelopingAlgebra R l)
      (Set.range fun y : n ↦ ι R (y : l) - algebraMap R _ (ψ y))).restrictScalars R).liftQ
    (lift R χ).toLinearMap (fun u hu ↦ by
      change u ∈ Submodule.span _ _ at hu
      induction hu using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨y, rfl⟩ := hx
        simp [hχ]
      | zero => simp
      | add x y _ _ hx hy => simp_all
      | smul a x _ hx => simp_all) ∘ₗ
  (Submodule.Quotient.restrictScalarsEquiv R _).symm.toLinearMap

/-- `leviWhittakerEval` on a class. -/
theorem leviWhittakerEval_mk (χ : LieCharacter R l) (hχ : ∀ y : n, χ y = ψ y)
    (u : UniversalEnvelopingAlgebra R l) :
    leviWhittakerEval l n ψ χ hχ (Submodule.Quotient.mk u) = lift R χ u := rfl

/-- `leviWhittakerEval` is `U(𝔩)`-linear through `χ`. -/
theorem leviWhittakerEval_smul (χ : LieCharacter R l) (hχ : ∀ y : n, χ y = ψ y)
    (a : UniversalEnvelopingAlgebra R l) (w : leviWhittaker l n ψ) :
    leviWhittakerEval l n ψ χ hχ (a • w) = lift R χ a * leviWhittakerEval l n ψ χ hχ w := by
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  rw [← Submodule.Quotient.mk_smul, leviWhittakerEval_mk, leviWhittakerEval_mk, smul_eq_mul,
    map_mul]

/-- Non-triviality: if `ψ` extends to a character `χ` of `𝔩` and `R ≠ 0`, then `W⁻_L ≠ 0`
(`[1] ↦ 1` under `U(𝔩) → R` induced by `χ`).
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
theorem leviWhittaker_nontrivial [Nontrivial R] (χ : LieCharacter R l)
    (hχ : ∀ y : n, χ y = ψ y) : Nontrivial (leviWhittaker l n ψ) :=
  nontrivial_of_ne (Submodule.Quotient.mk 1) 0 fun h ↦ by
    simpa [leviWhittakerEval_mk] using congrArg (leviWhittakerEval l n ψ χ hχ) h

/-- Degenerate (`𝔫 = 0`): the Whittaker module is `U(𝔩)` itself, `1 ↦ [1]`.
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
theorem leviWhittaker_bot :
    ∃ e : UniversalEnvelopingAlgebra R l ≃ₗ[UniversalEnvelopingAlgebra R l]
      leviWhittaker l ⊥ (0 : LieCharacter R (⊥ : LieSubalgebra R l)),
      e 1 = Submodule.Quotient.mk 1 := by
  refine ⟨(Submodule.quotEquivOfEqBot _ ?_).symm, rfl⟩
  refine (Submodule.span_eq_bot).2 ?_
  rintro _ ⟨⟨y, hy⟩, rfl⟩
  rw [LieSubalgebra.mem_bot] at hy
  subst hy
  simp

/-- Non-triviality: if `ψ` extends to a character `χ` of `𝔩`, `R ≠ 0`, and a character `θ` of
`𝔤` restricts on `𝔭` to `(χ + μ) ∘ π`, then `MW_L ≠ 0` (`u ⊗ [v] ↦ θ(u) χ(v)`).
Catalogue: rt-con-verma-whittaker-module-levi-subalgebra. -/
theorem vermaWhittaker_nontrivial [Nontrivial R] (χ : LieCharacter R l)
    (hχ : ∀ y : n, χ y = ψ y) (θ : LieCharacter R L)
    (hθ : ∀ q : p, θ (q : L) = χ (π q) + μ (π q)) :
    Nontrivial (vermaWhittaker l p n ψ π μ) := by
  let F : UniversalEnvelopingAlgebra R L ⊗[R] leviWhittaker l n ψ →ₗ[R] R :=
    LinearMap.mul' R R ∘ₗ TensorProduct.map (lift R θ).toLinearMap (leviWhittakerEval l n ψ χ hχ)
  have hF (a : UniversalEnvelopingAlgebra R L) (t) : F (a • t) = lift R θ a * F t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul u w => simp [F, TensorProduct.smul_tmul', mul_assoc]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy, mul_add]
  refine nontrivial_of_ne (Submodule.Quotient.mk ((1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
    (Submodule.Quotient.mk 1 : leviWhittaker l n ψ))) 0 fun h ↦ ?_
  rw [Submodule.Quotient.mk_eq_zero] at h
  have key : ∀ t ∈ Submodule.span (UniversalEnvelopingAlgebra R L)
      (Set.range fun q : p × leviWhittaker l n ψ ↦
        ι R (q.1 : L) ⊗ₜ[R] q.2 - (1 : UniversalEnvelopingAlgebra R L) ⊗ₜ[R]
          ((ι R (π q.1) + algebraMap R _ (μ (π q.1))) • q.2)), F t = 0 := by
    intro t ht
    induction ht using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨⟨q, w⟩, rfl⟩ := hx
      simp only [map_sub, F, LinearMap.comp_apply, TensorProduct.map_tmul,
        LinearMap.mul'_apply, AlgHom.toLinearMap_apply, leviWhittakerEval_smul, map_add,
        lift_ι_apply, AlgHom.commutes, map_one, one_mul, hθ]
      simp [Algebra.algebraMap_self]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul a x _ hx => simp [hF, hx]
  simpa [F, leviWhittakerEval_mk] using key _ h

/-- Degenerate: a zero line has no generator.
Catalogue: rt-con-canonical-generators-e-i-r-right-action-n-i-u-u. -/
theorem simpleRootVectorFields_bot {k n A ι : Type} [Field k] [LieRing n] [LieAlgebra k n]
    [CommRing A] [Algebra k A] (a : n →ₗ⁅k⁆ Derivation k A A) (line : ι → Submodule k n) (i : ι)
    (h : line i = ⊥) : simpleRootVectorFields a line i = ∅ := by
  simp [simpleRootVectorFields, h]

/-- Non-instance: for a faithful action the zero vector field is not a generator.
Catalogue: rt-con-canonical-generators-e-i-r-right-action-n-i-u-u. -/
theorem zero_not_mem_simpleRootVectorFields {k n A ι : Type} [Field k] [LieRing n]
    [LieAlgebra k n] [CommRing A] [Algebra k A] (a : n →ₗ⁅k⁆ Derivation k A A)
    (ha : Function.Injective a) (line : ι → Submodule k n) (i : ι) :
    0 ∉ simpleRootVectorFields a line i := by
  rintro ⟨e, ⟨-, he0⟩, hae⟩
  exact he0 (ha (hae.trans (map_zero a).symm))

/-- Characterisation: on a one-dimensional line the generators agree up to a scalar.
Catalogue: rt-con-canonical-generators-e-i-r-right-action-n-i-u-u. -/
theorem simpleRootVectorFields_proportional {k n A ι : Type} [Field k] [LieRing n]
    [LieAlgebra k n] [CommRing A] [Algebra k A] (a : n →ₗ⁅k⁆ Derivation k A A)
    (line : ι → Submodule k n) (i : ι) (h1 : Module.finrank k (line i) = 1)
    (D D' : Derivation k A A) (hD : D ∈ simpleRootVectorFields a line i)
    (hD' : D' ∈ simpleRootVectorFields a line i) : ∃ c : k, D' = c • D := by
  obtain ⟨e, ⟨he, he0⟩, rfl⟩ := hD
  obtain ⟨e', ⟨he', -⟩, rfl⟩ := hD'
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨e, he⟩ : line i)
    fun h ↦ he0 (congrArg Subtype.val h)).1 h1 ⟨e', he'⟩
  have hce : c • e = e' := congrArg Subtype.val hc
  exact ⟨c, by rw [← hce, map_smul]⟩

end LieAlgebra

namespace BGGResolution

end BGGResolution
