import Canon.RepresentationTheory.Modular.SpringerFiber
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Lie.Classical

namespace SpringerFiberSanity

open RootPairing LieAlgebra FlagVariety

attribute [local instance] LieRing.ofAssociativeRing

/-- The matrices whose entries at the positions in `S` vanish. -/
def vanish (R : Type*) [CommRing R] {n : ℕ} (S : Set (Fin n × Fin n)) :
    Submodule R (Matrix (Fin n) (Fin n) R) where
  carrier := {x | ∀ p ∈ S, x p.1 p.2 = 0}
  add_mem' := by intro a b ha hb p hp; simp [ha p hp, hb p hp]
  zero_mem' := by intro p _; rfl
  smul_mem' := by intro c x hx p hp; simp [hx p hp]

lemma mem_vanish {R : Type*} [CommRing R] {n : ℕ} {S : Set (Fin n × Fin n)}
    {x : Matrix (Fin n) (Fin n) R} : x ∈ vanish R S ↔ ∀ p ∈ S, x p.1 p.2 = 0 := Iff.rfl

/-- The upper Borel `𝔟 ⊆ 𝔤𝔩₂(R)`. -/
abbrev b2 (R : Type*) [CommRing R] := vanish R {((1 : Fin 2), (0 : Fin 2))}

/-- The strictly upper triangular `𝔫 ⊆ 𝔤𝔩₂(ℚ)`. -/
abbrev n2 := vanish ℚ {((0 : Fin 2), (0 : Fin 2)), (1, 0), (1, 1)}

/-- The upper Borel `𝔟 ⊆ 𝔤𝔩₃(ℚ)`. -/
abbrev b3 := vanish ℚ {((1 : Fin 3), (0 : Fin 3)), (2, 0), (2, 1)}

/-- The strictly upper triangular `𝔫 ⊆ 𝔤𝔩₃(ℚ)`. -/
abbrev n3 := vanish ℚ {((0 : Fin 3), (0 : Fin 3)), (1, 1), (2, 2), (1, 0), (2, 0), (2, 1)}

/-- The trace form `κ(x, y) = tr(xy)` on `𝔤𝔩_n(ℚ)`. -/
def κ (n : ℕ) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] ℚ :=
  (LinearMap.mul ℚ _).compr₂ (Matrix.traceLinearMap _ ℚ ℚ)

lemma κ_apply (n : ℕ) (x y : Matrix (Fin n) (Fin n) ℚ) : κ n x y = (x * y).trace := rfl

/-- The simple root vectors `E₀₁, E₁₂` of `𝔤𝔩₃`. -/
def e3 : Fin 2 → Matrix (Fin 3) (Fin 3) ℚ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0], !![0, 0, 0; 0, 0, 1; 0, 0, 0]]

/-- The grading element `z = diag(1, 0)` of `𝔤𝔩₂(ℚ)`. -/
def z : Matrix (Fin 2) (Fin 2) ℚ := !![1, 0; 0, 0]

lemma lie_z (x : Matrix (Fin 2) (Fin 2) ℚ) : ⁅z, x⁆ = !![0, x 0 1; -x 1 0, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> simp [z]

lemma mem_eigenspace_z {x : Matrix (Fin 2) (Fin 2) ℚ} {μ : ℚ} :
    x ∈ Module.End.eigenspace (ad ℚ _ z) μ ↔ !![0, x 0 1; -x 1 0, 0] = μ • x := by
  rw [Module.End.mem_eigenspace_iff, ad_apply, lie_z]

lemma κ2_E01 (x : Matrix (Fin 2) (Fin 2) ℚ) : κ 2 x !![0, 1; 0, 0] = x 1 0 := by
  simp only [κ_apply, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two]; simp

lemma κ3_e3_zero (x : Matrix (Fin 3) (Fin 3) ℚ) : κ 3 x (e3 0) = x 1 0 := by
  simp only [κ_apply, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; simp [e3]

lemma κ3_e3_one (x : Matrix (Fin 3) (Fin 3) ℚ) : κ 3 x (e3 1) = x 2 1 := by
  simp only [κ_apply, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]; simp [e3]

/-- The upper triangular subgroup of `GL₂(K)`. -/
def upperGL (K : Type*) [Field K] : Subgroup (Matrix.GeneralLinearGroup (Fin 2) K) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0}
  mul_mem' := by
    intro a b ha hb
    change (a : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 at ha
    change (b : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 at hb
    change ((a : Matrix (Fin 2) (Fin 2) K) * b) 1 0 = 0
    simp [Matrix.mul_apply, ha, hb]
  one_mem' := by change (1 : Matrix (Fin 2) (Fin 2) K) 1 0 = 0; simp
  inv_mem' := by
    intro g hg
    change (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 at hg
    change ((g⁻¹ : Matrix.GeneralLinearGroup (Fin 2) K) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    have h := congrArg (fun m : Matrix (Fin 2) (Fin 2) K => (m 1 0, m 0 0)) (Units.inv_mul g)
    simp only [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_zero, add_zero, Prod.mk.injEq,
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), Matrix.one_apply_eq] at h
    exact (mul_eq_zero.1 h.1).resolve_right (right_ne_zero_of_mul_eq_one h.2)

/-- `GL₂(K)` acting on `𝔤𝔩₂(K)` by conjugation, and its upper triangular subgroup. -/
def borelConj (K : Type*) [Field K] : Subgroup (ConjAct (Matrix.GeneralLinearGroup (Fin 2) K)) :=
  (upperGL K).comap ConjAct.ofConjAct.toMonoidHom

/-- If `gM = Xg` with `M` upper triangular and `X = c E₀₁`, `c ≠ 0` (a regular nilpotent),
then `g` is upper triangular. -/
lemma lower_eq_zero {K : Type*} [Field K] (g M X : Matrix (Fin 2) (Fin 2) K) (hM : M 1 0 = 0)
    (h00 : X 0 0 = 0) (h10 : X 1 0 = 0) (h11 : X 1 1 = 0) (h01 : X 0 1 ≠ 0) (h : g * M = X * g) :
    g 1 0 = 0 := by
  have e10 := congrFun (congrFun h 1) 0
  have e00 := congrFun (congrFun h 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at e10 e00
  have : X 0 1 * (g 1 0 * g 1 0) = 0 := by
    linear_combination g 0 0 * e10 - g 1 0 * e00 - (g 0 0 * g 1 1 - g 1 0 * g 0 1) * hM +
      g 0 0 ^ 2 * h10 + g 0 0 * g 1 0 * h11 - g 1 0 * g 0 0 * h00
  exact mul_self_eq_zero.1 ((mul_eq_zero.1 this).resolve_left h01)

/-- The sign representation of `ℤˣ` on `ℚ`. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := ((u : ℤ) : ℚ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [mul_comm]

section ChevalleyZForm

variable {ι M N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} (b : P.Base)

/-- Geck's matrices `h_i, e_i, f_i` lie in the `ℤ`-form `𝔤_ℤ`, for every root datum. -/
theorem lieAlgebra_le_chevalleyZForm : GeckConstruction.lieAlgebra b ≤ chevalleyZForm b :=
  le_sInf fun _ hL => hL.1

/-- With `x` the `ℤ`-form contains the divided powers `(ad e_i)^n x / n!` and `(ad f_i)^n x / n!`. -/
theorem dividedPower_mem_chevalleyZForm (i : b.support) (n : ℕ)
    {x y : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ} (hx : x ∈ chevalleyZForm b)
    (h : n.factorial • y = (ad ℤ _ (GeckConstruction.e i) ^ n) x ∨
      n.factorial • y = (ad ℤ _ (GeckConstruction.f i) ^ n) x) : y ∈ chevalleyZForm b := by
  rw [chevalleyZForm, ← SetLike.mem_coe, LieSubalgebra.coe_sInf]
  exact Set.mem_iInter₂.2 fun L hL => hL.2 i n x (sInf_le hL hx) y h

/-- The generator `h_i` of the Cartan `ℤ`-form `𝔱_ℤ`. -/
noncomputable def cartanH (i : b.support) : chevalleyCartanZForm b :=
  ⟨⟨GeckConstruction.h i, lieAlgebra_le_chevalleyZForm b (GeckConstruction.h_mem_lieAlgebra i)⟩,
    GeckConstruction.h_mem_cartanSubalgebra i⟩

/-- The simple root vector `e_i` does not lie in the Cartan `ℤ`-form `𝔱_ℤ`. -/
theorem e_not_mem_chevalleyCartanZForm (i : b.support) :
    (⟨GeckConstruction.e i,
      lieAlgebra_le_chevalleyZForm b (GeckConstruction.e_mem_lieAlgebra i)⟩ : chevalleyZForm b) ∉
      chevalleyCartanZForm b := by
  intro h
  have h' : GeckConstruction.e i ∈ Submodule.span ℤ (Set.range (GeckConstruction.h (b := b))) := h
  obtain ⟨d, hd⟩ := GeckConstruction.span_range_h_le_range_diagonal h'
  have := congrFun (congrFun hd (Sum.inr i)) (Sum.inl i)
  simp [GeckConstruction.e] at this

/-- The ring `S = S(𝔱_ℤ)` is commutative (a symmetric, not a tensor, algebra). -/
theorem chevalleySymmetricAlgebra_mul_comm (x y : chevalleySymmetricAlgebra b) :
    x * y = y * x := mul_comm x y

/-- The entry at the root `α_i` of an element of `𝔱_ℤ`, a functional on `𝔱_ℤ`. -/
def cartanEntry (i : b.support) : chevalleyCartanZForm b →ₗ[ℤ] ℤ where
  toFun x := ((x : chevalleyZForm b) : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ) (Sum.inr i)
    (Sum.inr i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `S = S(𝔱_ℤ)` is not the ground ring, for every root datum, simply laced or not: its generators
`h_i` of degree one are no constants. -/
theorem ι_h_not_mem_range_algebraMap (i : b.support) :
    SymmetricAlgebra.ι ℤ (chevalleyCartanZForm b) (cartanH b i) ∉
      Set.range (algebraMap ℤ (chevalleySymmetricAlgebra b)) := by
  rintro ⟨n, hn⟩
  have h0 : n = 0 := by
    have h := congrArg (SymmetricAlgebra.algebraMapInv (M := chevalleyCartanZForm b)) hn
    exact (SymmetricAlgebra.algebraMap_leftInverse _ n).symm.trans
      (h.trans (SymmetricAlgebra.algebraMapInv_ι _))
  subst h0
  rw [map_zero] at hn
  have h3 : cartanEntry b i (cartanH b i) = 0 :=
    (SymmetricAlgebra.lift_ι_apply (cartanEntry b i) _).symm.trans
      ((congrArg (SymmetricAlgebra.lift (cartanEntry b i)) hn).symm.trans (map_zero _))
  change GeckConstruction.h (b := b) i (Sum.inr i) (Sum.inr i) = 0 at h3
  rw [GeckConstruction.h_eq_diagonal, Matrix.diagonal_apply_eq] at h3
  simp at h3

/-- The matrices of `𝔤_ℤ` are traceless. -/
theorem chevalleyZForm_le_sl :
    chevalleyZForm b ≤ LieAlgebra.SpecialLinear.sl (b.support ⊕ ι) ℤ := by
  have key {x y : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ} (g : Matrix (b.support ⊕ ι) _ ℤ) (n : ℕ)
      (hx : Matrix.trace x = 0) (h : n.factorial • y = (ad ℤ _ g ^ n) x) : Matrix.trace y = 0 := by
    have ht : Matrix.trace ((ad ℤ _ g ^ n) x) = 0 := by
      cases n with
      | zero => simpa using hx
      | succ n =>
        rw [pow_succ', Module.End.mul_apply, ad_apply, Ring.lie_def, Matrix.trace_sub,
          Matrix.trace_mul_comm, sub_self]
    rw [← h, Matrix.trace_smul, nsmul_eq_mul] at ht
    exact (mul_eq_zero.1 ht).resolve_left (by exact_mod_cast n.factorial_ne_zero)
  refine sInf_le ⟨?_, fun i n x hx y h => h.elim (key _ n hx) (key _ n hx)⟩
  rw [GeckConstruction.lieAlgebra, LieSubalgebra.lieSpan_le]
  rintro _ ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩)
  · change Matrix.trace (n := b.support ⊕ ι) (R := ℤ) _ = 0
    have hs : ∑ j, P.pairingIn ℤ j i = -∑ j, P.pairingIn ℤ j i := by
      let := P.indexNeg
      rw [← Finset.sum_neg_distrib]
      exact (Fintype.sum_equiv (Equiv.neg ι) _ _ fun j => by simp)
    simp [GeckConstruction.h_def, Matrix.trace, Fintype.sum_sum_type]
    omega
  · change Matrix.trace (n := b.support ⊕ ι) (R := ℤ) _ = 0
    have hr : P.root i ≠ 0 := P.ne_zero _
    simp [GeckConstruction.e, Matrix.trace, Fintype.sum_sum_type, hr]
  · change Matrix.trace (n := b.support ⊕ ι) (R := ℤ) _ = 0
    have hr : P.root i ≠ 0 := P.ne_zero _
    have hs (j : ι) : P.root j ≠ P.root j - P.root i := fun h => hr (by
      rw [eq_sub_iff_add_eq] at h
      exact add_eq_left.1 h)
    simp [GeckConstruction.f, Matrix.trace, Fintype.sum_sum_type, hs]

/-- `𝔤_ℤ` is not all integral matrices: the identity matrix is not in it. -/
theorem one_notMem_chevalleyZForm [Nonempty ι] :
    (1 : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ) ∉ chevalleyZForm b := by
  intro h1
  have := chevalleyZForm_le_sl b h1
  change Matrix.trace (n := b.support ⊕ ι) (R := ℤ) _ = 0 at this
  rw [Matrix.trace_one] at this
  exact Fintype.card_ne_zero (α := b.support ⊕ ι) (by exact_mod_cast this)

/-- The square of `e_i` has even entries. -/
theorem even_e_mul_e [P.IsReduced] (i : b.support) (a c : b.support ⊕ ι) :
    Even ((GeckConstruction.e i * GeckConstruction.e i : Matrix (b.support ⊕ ι) _ ℤ) a c) := by
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : IsAddTorsionFree M := .of_isTorsionFree ℤ M
  have hi : (i : ι) ≠ P.reflectionPerm i i := fun h => by
    have := congrArg P.root h
    rw [P.root_reflectionPerm, P.reflection_apply_self] at this
    exact P.ne_zero (i : ι) (self_eq_neg.1 this)
  have h2 (k : ι) : P.root k ≠ P.root i + P.root i := fun h =>
    P.nsmul_notMem_range_root (i := i) (n := 2) ⟨k, by rw [h, two_nsmul]⟩
  rw [Matrix.mul_apply, Fintype.sum_sum_type]
  refine (Finset.even_sum _ fun k _ => ?_).add (Finset.even_sum _ fun k _ => ?_)
  · rcases a with a | a <;> rcases c with c | c <;> simp [GeckConstruction.e]
    split_ifs with h
    · rw [h.1, b.cartanMatrix_apply_same]
      exact even_two
    all_goals exact Even.zero
  · rcases a with a | a <;> rcases c with c | c <;> simp [GeckConstruction.e] <;>
      split_ifs with h h' <;> try exact Even.zero
    · exact absurd (h ▸ h'.2) hi
    · refine absurd ?_ (h2 (P.reflectionPerm c c))
      rw [h'.2, P.root_reflectionPerm, P.reflection_apply_self] at h
      rw [P.root_reflectionPerm, P.reflection_apply_self]
      linear_combination (norm := module) h
    · exact absurd (h ▸ h') (h2 a)
    · rw [P.chainBotCoeff_of_add (P.linearIndependent_of_add_mem_range_root' ⟨k, h⟩)
        (h.trans (add_comm _ _)), mul_comm]
      exact_mod_cast Int.even_mul_succ_self ((P.chainBotCoeff i c : ℤ) + 1)

/-- **Half of `⁅e_i, ⁅e_i, e_j⁆⁆` lies in `𝔤_ℤ`**: in `B₂`, with `α_i` short, this is the vector of the
root `2α_i + α_j`, which the Lie ring generated by the `h_i, e_i, f_i` misses. -/
theorem exists_half_lie_lie [P.IsReduced] (i j : b.support) : ∃ y ∈ chevalleyZForm b,
    2 • y = ⁅GeckConstruction.e i, ⁅GeckConstruction.e i, GeckConstruction.e (b := b) j⁆⁆ := by
  choose E hE using fun a c => (even_e_mul_e b i a c).exists_two_nsmul
  have hE' : 2 • (Matrix.of E) = GeckConstruction.e i * GeckConstruction.e (b := b) i :=
    Matrix.ext fun a c => (hE a c).symm
  let x : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ := GeckConstruction.e i
  let z : Matrix (b.support ⊕ ι) (b.support ⊕ ι) ℤ := GeckConstruction.e j
  have h : 2 • (Matrix.of E * z - x * z * x + z * Matrix.of E) = ⁅x, ⁅x, z⁆⁆ := by
    have h1 : 2 • (Matrix.of E * z) = x * x * z := by rw [← smul_mul_assoc, hE']
    have h2 : 2 • (z * Matrix.of E) = z * (x * x) := by rw [← mul_smul_comm, hE']
    rw [smul_add, smul_sub, h1, h2, Ring.lie_def, Ring.lie_def]
    noncomm_ring
  refine ⟨_, dividedPower_mem_chevalleyZForm b i 2
    (lieAlgebra_le_chevalleyZForm b (GeckConstruction.e_mem_lieAlgebra j)) (Or.inl ?_), h⟩
  rw [Nat.factorial_two, h, pow_two]
  rfl

end ChevalleyZForm

/-- Case `𝔭 = 𝔟`: for `z = diag(1, 0)` the Levi `𝔪` is the Cartan of diagonal matrices. -/
theorem mem_gradedLevi_iff (x : Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ gradedLevi ℚ z ↔ x 0 1 = 0 ∧ x 1 0 = 0 := by
  rw [gradedLevi, mem_eigenspace_z]
  constructor
  · intro h
    have h1 := congrFun (congrFun h 0) 1
    have h2 := congrFun (congrFun h 1) 0
    simp at h1 h2
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]

/-- For `𝔭 = 𝔟`, the root vector `E₀₁` lies in the nilradical `𝔯 = 𝔫₊`. -/
theorem E01_mem_gradedNilradical : !![(0 : ℚ), 1; 0, 0] ∈ gradedNilradical ℚ z := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [mem_eigenspace_z]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The Cartan element `z` itself is not in the nilradical `𝔯` (weight `0` is excluded). -/
theorem z_not_mem_gradedNilradical : z ∉ gradedNilradical ℚ z := by
  have hle : gradedNilradical ℚ z ≤ vanish ℚ {((0 : Fin 2), (0 : Fin 2))} := by
    refine iSup_le fun n x hx => ?_
    rw [mem_eigenspace_z] at hx
    have := congrFun (congrFun hx 0) 0
    simp at this
    have h := this.resolve_left (by positivity)
    exact mem_vanish.2 fun p hp => by rw [Set.mem_singleton_iff] at hp; subst hp; exact h
  intro h
  have := hle h
  simp [mem_vanish, z] at this

/-- Case `𝔭 = 𝔟`: for `z = diag(1, 0)` the nilradical `𝔯` is exactly `𝔫₊`, the strictly upper
triangular matrices. -/
theorem mem_gradedNilradical_iff (x : Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ gradedNilradical ℚ z ↔ x 0 0 = 0 ∧ x 1 0 = 0 ∧ x 1 1 = 0 := by
  constructor
  · have hle : gradedNilradical ℚ z ≤ n2 := by
      refine iSup_le fun n y hy => ?_
      rw [mem_eigenspace_z] at hy
      have h00 := congrFun (congrFun hy 0) 0
      have h10 := congrFun (congrFun hy 1) 0
      have h11 := congrFun (congrFun hy 1) 1
      simp at h00 h10 h11
      have h10' : ((n : ℚ) + 2) * y 1 0 = 0 := by linear_combination -h10
      have hpos : (n : ℚ) + 1 ≠ 0 := by positivity
      have hpos' : (n : ℚ) + 2 ≠ 0 := by positivity
      refine mem_vanish.2 fun p hp => ?_
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
      rcases hp with rfl | rfl | rfl
      · exact h00.resolve_left hpos
      · exact (mul_eq_zero.1 h10').resolve_left hpos'
      · exact h11.resolve_left hpos
    intro hx
    have h := mem_vanish.1 (hle hx)
    exact ⟨h (0, 0) (by simp), h (1, 0) (by simp), h (1, 1) (by simp)⟩
  · rintro ⟨h00, h10, h11⟩
    refine Submodule.mem_iSup_of_mem 0 ?_
    rw [mem_eigenspace_z]
    ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10, h11]

/-- For `𝔭 = 𝔟`: the negative root vector `E₁₀` is not in the nilradical `𝔯 = 𝔫₊`. -/
theorem E10_not_mem_gradedNilradical : !![(0 : ℚ), 0; 1, 0] ∉ gradedNilradical ℚ z := by
  rw [mem_gradedNilradical_iff]
  simp

/-- For `z = 0` (`𝔭 = 𝔪 = 𝔤𝔩₂`) the abelian summand `𝔪_0` (the centre) does not contain `E₀₁`. -/
theorem E01_not_mem_gradedLeviCenter :
    !![(0 : ℚ), 1; 0, 0] ∉ gradedLeviCenter ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
  intro h
  rw [gradedLeviCenter, Submodule.mem_inf, Submodule.mem_iInf] at h
  have hy : !![(0 : ℚ), 0; 1, 0] ∈ gradedLevi ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ) := by
    simp [gradedLevi]
  have := Submodule.mem_iInf _ |>.1 (h.2 _) hy
  rw [LinearMap.mem_ker, ad_apply, Ring.lie_def] at this
  have h00 := congrFun (congrFun this 0) 0
  simp at h00

/-- The case `𝔭 = 𝔟` (`s = 0`, `𝔪 = 𝔪_0`): for `z = diag(1, 0)` the Levi `𝔪 = 𝔥` is abelian, so
it is its own centre `𝔪_0`. -/
theorem gradedLeviCenter_eq_gradedLevi : gradedLeviCenter ℚ z = gradedLevi ℚ z := by
  refine le_antisymm inf_le_left fun x hx => Submodule.mem_inf.2 ⟨hx, ?_⟩
  refine (Submodule.mem_iInf _).2 fun y => (Submodule.mem_iInf _).2 fun hy => ?_
  obtain ⟨hx1, hx2⟩ := (mem_gradedLevi_iff x).1 hx
  obtain ⟨hy1, hy2⟩ := (mem_gradedLevi_iff y).1 hy
  rw [LinearMap.mem_ker, ad_apply, Ring.lie_def]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2, hy1, hy2, mul_comm]

/-- For `z = diag(1, 0)` the parabolic `𝔭` contains the positive root vector `E₀₁`. -/
theorem E01_mem_gradedParabolic : !![(0 : ℚ), 1; 0, 0] ∈ gradedParabolic ℚ z := by
  refine Submodule.mem_iSup_of_mem 1 ?_
  rw [mem_eigenspace_z]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- For `z = diag(1, 0)` the parabolic `𝔭 = 𝔟` does not contain the negative root vector `E₁₀`. -/
theorem E10_not_mem_gradedParabolic : !![(0 : ℚ), 0; 1, 0] ∉ gradedParabolic ℚ z := by
  have hle : gradedParabolic ℚ z ≤ b2 ℚ := by
    refine iSup_le fun n x hx => ?_
    rw [mem_eigenspace_z] at hx
    have := congrFun (congrFun hx 1) 0
    simp [neg_eq_iff_add_eq_zero] at this
    have h : ((n : ℚ) + 1) * x 1 0 = 0 := by linear_combination this
    exact mem_vanish.2 fun p hp => by
      rw [Set.mem_singleton_iff] at hp; subst hp
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
  intro h
  have := hle h
  simp [mem_vanish] at this

/-- The complement `𝔫` of `𝔭 = 𝔟` contains the negative root vector `E₁₀`. -/
theorem E10_mem_gradedOppositeNilradical :
    !![(0 : ℚ), 0; 1, 0] ∈ gradedOppositeNilradical ℚ z := by
  refine Submodule.mem_iSup_of_mem 0 ?_
  rw [mem_eigenspace_z]
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- The complement `𝔫` of `𝔭 = 𝔟` does not contain the positive root vector `E₀₁`. -/
theorem E01_not_mem_gradedOppositeNilradical :
    !![(0 : ℚ), 1; 0, 0] ∉ gradedOppositeNilradical ℚ z := by
  have hle : gradedOppositeNilradical ℚ z ≤ vanish ℚ {((0 : Fin 2), (1 : Fin 2))} := by
    refine iSup_le fun n x hx => ?_
    rw [mem_eigenspace_z] at hx
    have := congrFun (congrFun hx 0) 1
    simp at this
    have h : ((n : ℚ) + 2) * x 0 1 = 0 := by linear_combination this
    exact mem_vanish.2 fun p hp => by
      rw [Set.mem_singleton_iff] at hp; subst hp
      exact (mul_eq_zero.1 h).resolve_left (by positivity)
  intro h
  have := hle h
  simp [mem_vanish] at this

/-- For `z = diag(1, 0)` the parabolic `𝔭` is exactly the upper Borel `𝔟`: the Cartan `𝔥`
(weight `0`) plus `E₀₁` (weight `1`). -/
theorem mem_gradedParabolic_iff (x : Matrix (Fin 2) (Fin 2) ℚ) :
    x ∈ gradedParabolic ℚ z ↔ x 1 0 = 0 := by
  constructor
  · intro hx
    by_contra h10
    have hx' : x - !![x 0 0, x 0 1; 0, x 1 1] ∈ gradedParabolic ℚ z := by
      refine Submodule.sub_mem _ hx ?_
      have h0 : !![x 0 0, 0; 0, x 1 1] ∈ gradedParabolic ℚ z := by
        refine Submodule.mem_iSup_of_mem 0 ?_
        rw [mem_eigenspace_z]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      have h1 : !![0, x 0 1; 0, 0] ∈ gradedParabolic ℚ z := by
        refine Submodule.mem_iSup_of_mem 1 ?_
        rw [mem_eigenspace_z]
        ext i j; fin_cases i <;> fin_cases j <;> simp
      convert Submodule.add_mem _ h0 h1 using 1
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have hE : x - !![x 0 0, x 0 1; 0, x 1 1] = x 1 0 • !![(0 : ℚ), 0; 1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    rw [hE] at hx'
    exact E10_not_mem_gradedParabolic <| by
      simpa [h10] using Submodule.smul_mem _ (x 1 0)⁻¹ hx'
  · intro h10
    have h0 : !![x 0 0, 0; 0, x 1 1] ∈ gradedParabolic ℚ z := by
      refine Submodule.mem_iSup_of_mem 0 ?_
      rw [mem_eigenspace_z]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    have h1 : !![0, x 0 1; 0, 0] ∈ gradedParabolic ℚ z := by
      refine Submodule.mem_iSup_of_mem 1 ?_
      rw [mem_eigenspace_z]
      ext i j; fin_cases i <;> fin_cases j <;> simp
    convert Submodule.add_mem _ h0 h1 using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [h10]

/-- The source's ⸢`𝔭` contains `𝔥`⸣: the grading element `z = diag(1, 0)` lies in `𝔭`. -/
theorem z_mem_gradedParabolic : z ∈ gradedParabolic ℚ z :=
  (mem_gradedParabolic_iff z).2 (by simp [z])

/-- The Cartan element `z = diag(1, 0)` is not in the complement `𝔫` (weight `0` is excluded). -/
theorem z_not_mem_gradedOppositeNilradical : z ∉ gradedOppositeNilradical ℚ z := by
  have hle : gradedOppositeNilradical ℚ z ≤ vanish ℚ {((0 : Fin 2), (0 : Fin 2))} := by
    refine iSup_le fun n x hx => ?_
    rw [mem_eigenspace_z] at hx
    have := congrFun (congrFun hx 0) 0
    simp at this
    have h := this.resolve_left (by linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)])
    exact mem_vanish.2 fun p hp => by rw [Set.mem_singleton_iff] at hp; subst hp; exact h
  intro h
  have := hle h
  simp [mem_vanish, z] at this

/-- Degenerate grading `z = 0`: every element has weight `0`, so `𝔭 = 𝔤𝔩₂`. -/
theorem gradedParabolic_zero : gradedParabolic ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ) = ⊤ := by
  refine eq_top_iff.2 fun x _ => Submodule.mem_iSup_of_mem 0 ?_
  rw [Module.End.mem_eigenspace_iff]
  simp

/-- Degenerate grading `z = 0`: there are no negative weights, so `𝔫 = 0`. -/
theorem gradedOppositeNilradical_zero :
    gradedOppositeNilradical ℚ (0 : Matrix (Fin 2) (Fin 2) ℚ) = ⊥ := by
  refine iSup_eq_bot.2 fun n => (Submodule.eq_bot_iff _).2 fun x hx => ?_
  rw [Module.End.mem_eigenspace_iff] at hx
  simp at hx
  exact (smul_eq_zero.1 hx.symm).resolve_left (by linarith [(n.cast_nonneg : (0 : ℚ) ≤ n)])

/-- For `𝔤𝔩₂` (as for `𝔰𝔩₂`), `O ⊆ 𝔤/𝔟 ≅ ℚ` is the set of nonzero vectors. -/
theorem mkQ_mem_openBorelOrbit_iff (x : Matrix (Fin 2) (Fin 2) ℚ) :
    (b2 ℚ).mkQ x ∈ openBorelOrbit (b2 ℚ) n2 (κ 2) (fun _ : Unit => !![0, 1; 0, 0]) ↔
      x 1 0 ≠ 0 := by
  constructor
  · rintro ⟨x', ⟨-, hne⟩, hx⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
    have h1 : x' 1 0 - x 1 0 = 0 := hx (1, 0) rfl
    have h2 := hne ()
    rw [κ2_E01] at h2
    intro h0
    exact h2 (by linarith)
  · intro h
    refine ⟨x, ⟨fun y hy => ?_, fun _ => ?_⟩, rfl⟩
    · simp only [mem_vanish, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
        forall_eq] at hy
      intro p hp
      simp only [Set.mem_singleton_iff] at hp
      subst hp
      simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two]
      simp [hy]
    · rw [κ2_E01]; exact h

/-- `𝔫`-invariance is needed: in `𝔤𝔩₃` the class of `E₁₀ + E₂₁ + E₂₀` is not in `O`. -/
theorem not_mem_openBorelOrbit_gl3 :
    (b3).mkQ !![0, 0, 0; 1, 0, 0; 1, 1, 0] ∉ openBorelOrbit b3 n3 (κ 3) e3 := by
  rintro ⟨x, ⟨hinv, -⟩, hx⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  have h20 := hx (2, 0) (by simp)
  have hn : !![(0 : ℚ), 0, 0; 0, 0, 1; 0, 0, 0] ∈ n3 := by
    simp [mem_vanish]
  have := hinv _ hn (1, 0) (by simp)
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at this
  simp at this h20
  linarith

/-- ALL negative simple root components must be nonzero: in `𝔤𝔩₃` the class of `E₁₀` (nonzero
`-α₁`-component, zero `-α₂`-component) is not in `O`. -/
theorem E10_notMem_openBorelOrbit_gl3 :
    (b3).mkQ !![0, 0, 0; 1, 0, 0; 0, 0, 0] ∉ openBorelOrbit b3 n3 (κ 3) e3 := by
  rintro ⟨x, ⟨-, hne⟩, hx⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  have h21 := hx (2, 1) (by simp)
  have h := hne 1
  rw [κ3_e3_one] at h
  simp at h21
  exact h h21

/-- `O` is stable under the dilations `v ↦ c v`, `c ≠ 0`. -/
theorem smul_mem_openBorelOrbit {K L ι : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    {𝔟 𝔫 : Submodule K L} {κ : L →ₗ[K] L →ₗ[K] K} {e : ι → L} {v : L ⧸ 𝔟}
    (hv : v ∈ openBorelOrbit 𝔟 𝔫 κ e) {c : K} (hc : c ≠ 0) :
    c • v ∈ openBorelOrbit 𝔟 𝔫 κ e := by
  obtain ⟨x, ⟨hinv, hne⟩, rfl⟩ := hv
  refine ⟨c • x, ⟨fun y hy => ?_, fun i => ?_⟩, by simp⟩
  · rw [lie_smul]; exact 𝔟.smul_mem c (hinv y hy)
  · rw [map_smul, LinearMap.smul_apply, smul_eq_mul]; exact mul_ne_zero hc (hne i)

/-- In `𝔤𝔩₃` the class of `f₁ + f₂ = E₁₀ + E₂₁` lies in `O` (it is `⊥ [𝔫,𝔫]`, not `⊥ 𝔫`). -/
theorem mem_openBorelOrbitPerp_gl3 :
    (b3).mkQ !![0, 0, 0; 1, 0, 0; 0, 1, 0] ∈ openBorelOrbitPerp b3 n3 (κ 3) e3 := by
  refine ⟨_, ⟨fun y hy y' hy' => ?_, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩, rfl⟩
  · simp only [mem_vanish, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
      forall_eq] at hy hy'
    simp only [κ_apply, Matrix.trace_fin_three, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
      Fin.sum_univ_three]
    simp [hy, hy']
  · rw [κ3_e3_zero]; simp
  · rw [κ3_e3_one]; simp

/-- Orthogonality to `[𝔫,𝔫]` is needed: the class of `E₁₀ + E₂₁ + E₂₀` is not in `O`. -/
theorem not_mem_openBorelOrbitPerp_gl3 :
    (b3).mkQ !![0, 0, 0; 1, 0, 0; 1, 1, 0] ∉ openBorelOrbitPerp b3 n3 (κ 3) e3 := by
  rintro ⟨x, ⟨hperp, -⟩, hx⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  have h20 := hx (2, 0) (by simp)
  have := hperp !![0, 1, 0; 0, 0, 0; 0, 0, 0] (by simp [mem_vanish])
    !![0, 0, 0; 0, 0, 1; 0, 0, 0] (by simp [mem_vanish])
  simp only [κ_apply, Matrix.trace_fin_three, Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three] at this
  simp at this h20
  linarith

/-- The components on both lines `𝔫_{-α_i}` must be nonzero: the class of `E₁₀` is not in `O`. -/
theorem E10_not_mem_openBorelOrbitPerp_gl3 :
    (b3).mkQ !![0, 0, 0; 1, 0, 0; 0, 0, 0] ∉ openBorelOrbitPerp b3 n3 (κ 3) e3 := by
  rintro ⟨x, ⟨-, hne⟩, hx⟩
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at hx
  have h21 := hx (2, 1) (by simp)
  have h := hne 1
  rw [κ3_e3_one] at h
  simp at h21
  exact h h21

/-- The Springer fibre of `GL₂` over the regular nilpotent `E₀₁` is one point. -/
theorem springerFiber_regular (K : Type*) [Field K] :
    springerFiber (borelConj K) (b2 K : Set (Matrix (Fin 2) (Fin 2) K)) !![0, 1; 0, 0] =
      {((1 : ConjAct (Matrix.GeneralLinearGroup (Fin 2) K)) : FlagVariety (borelConj K))} := by
  ext y
  simp only [springerFiber, grothendieckResolution, subalgebraAt, Set.mem_ofPred_eq,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl, hg⟩
    rw [ConjAct.units_smul_def, ConjAct.ofConjAct_inv, inv_inv] at hg
    set u : Matrix.GeneralLinearGroup (Fin 2) K := ConjAct.ofConjAct g with hu
    have hl := lower_eq_zero u.val (u⁻¹.val * !![0, 1; 0, 0] * u.val) !![0, 1; 0, 0]
      (hg (1, 0) rfl) (by simp) (by simp) (by simp) (by simp)
      (by rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul])
    rw [QuotientGroup.eq, mul_one]
    exact inv_mem (show g ∈ borelConj K from hl)
  · rintro rfl
    refine ⟨1, rfl, ?_⟩
    intro p hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    simp

/-- Degenerate case: the Springer fibre over `0` is the whole flag variety. -/
theorem springerFiber_zero (K : Type*) [Field K] :
    springerFiber (borelConj K) (b2 K : Set (Matrix (Fin 2) (Fin 2) K)) 0 = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  exact ⟨g, rfl, by simp⟩

/-- Over `A = ℚ`, the fibre at `x_O = 2E₀₁` (regular nilpotent after inverting `2`) is one point. -/
theorem springerFiberOver_rat :
    springerFiberOver (O := ℤ) (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℚ)) (upperGL ℚ)
      (b2 ℤ) !![0, 2; 0, 0] = {((1 : Matrix.GeneralLinearGroup (Fin 2) ℚ) : FlagVariety _)} := by
  have hspan : Submodule.span ℚ ((fun m : Matrix (Fin 2) (Fin 2) ℤ => m.map (algebraMap ℤ ℚ)) ''
      (b2 ℤ : Set _)) ≤ b2 ℚ := by
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩ p hp
    simp only [Set.mem_singleton_iff] at hp
    subst hp
    simp [Matrix.map_apply, (hm (1, 0) rfl : m 1 0 = 0)]
  ext y
  simp only [springerFiberOver, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, rfl, hg⟩
    simp only [MonoidHom.id_apply] at hg
    have hl := lower_eq_zero g.val
      (g⁻¹.val * (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ) * g.val)
      ((!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ ℚ))
      (hspan hg (1, 0) rfl) (by simp) (by simp) (by simp) (by simp)
      (by rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul])
    rw [QuotientGroup.eq, mul_one]
    exact inv_mem (show g ∈ upperGL ℚ from hl)
  · rintro rfl
    refine ⟨1, rfl, Submodule.subset_span ⟨!![0, 2; 0, 0], ?_, ?_⟩⟩
    · intro p hp
      simp only [Set.mem_singleton_iff] at hp
      subst hp
      simp
    · simp

/-- Over the residue field `A = 𝔽₂`, `x_O = 2E₀₁` reduces to `0`: the fibre is everything. -/
theorem springerFiberOver_zmod_two :
    springerFiberOver (O := ℤ) (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) (ZMod 2)))
      (upperGL (ZMod 2)) (b2 ℤ) !![0, 2; 0, 0] = Set.univ := by
  refine Set.eq_univ_of_forall fun y => ?_
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  have h0 : (!![0, 2; 0, 0] : Matrix (Fin 2) (Fin 2) ℤ).map (algebraMap ℤ (ZMod 2)) = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [show (2 : ZMod 2) = 0 from rfl]
  refine ⟨g, rfl, ?_⟩
  rw [h0, mul_zero, zero_mul]
  exact Submodule.zero_mem _

/-- Over `A = ℚ`, the `ℚ`-span of the image of `𝔟_ℤ` lies in the upper Borel of `𝔤𝔩₂(ℚ)`. -/
lemma span_map_b2_int_le :
    Submodule.span ℚ ((fun m : Matrix (Fin 2) (Fin 2) ℤ => m.map (algebraMap ℤ ℚ)) ''
      (b2 ℤ : Set _)) ≤ b2 ℚ := by
  rw [Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩ p hp
  simp only [Set.mem_singleton_iff] at hp
  subst hp
  simp [Matrix.map_apply, (hm (1, 0) rfl : m 1 0 = 0)]

/-- Direction of conjugation: at the regular semisimple `x_O = diag(1, 0)` the point `gB(ℚ)`,
`g = [[1,0],[1,1]]`, is not in the fibre (`Ad(g)⁻¹ x ∉ 𝔟` for every representative `g`, while
`Ad(g) x ∈ 𝔟` for the representative `[[1,-1],[1,0]]`). -/
theorem mk_notMem_springerFiberOver_semisimple (g : Matrix.GeneralLinearGroup (Fin 2) ℚ)
    (hg : g.val = !![1, 0; 1, 1]) :
    (g : FlagVariety (upperGL ℚ)) ∉ springerFiberOver (O := ℤ)
      (MonoidHom.id (Matrix.GeneralLinearGroup (Fin 2) ℚ)) (upperGL ℚ) (b2 ℤ)
      !![1, 0; 0, 0] := by
  rintro ⟨g', hg', hmem⟩
  rw [QuotientGroup.eq] at hg'
  have hB : ((g'⁻¹ * g : Matrix.GeneralLinearGroup (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0 := hg'
  have hx := span_map_b2_int_le hmem (1, 0) rfl
  have hinv : (g'⁻¹).val * g'.val = 1 := Units.inv_mul g'
  simp only [MonoidHom.id_apply] at hx
  simp only [Units.val_mul, hg, Matrix.mul_apply, Fin.sum_univ_two] at hB
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply] at hx
  have h00 := congrFun (congrFun hinv 0) 0
  have h10 := congrFun (congrFun hinv 1) 0
  have h11 := congrFun (congrFun hinv 1) 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h00 h10 h11
  simp at hB hx h00 h10 h11
  generalize (g'.val)⁻¹ 1 0 = r at *
  generalize (g'.val)⁻¹ 1 1 = s at *
  have hs : s = -r := by linarith
  subst hs
  by_cases hr : r = 0
  · rw [hr] at h11; simp at h11
  · have ha : g'.val 0 0 = 0 := (hx.resolve_left hr)
    have hc : g'.val 1 0 = 0 := by
      have : r * (g'.val 0 0 - g'.val 1 0) = 0 := by linear_combination h10
      rw [ha] at this; simpa [hr] using this
    rw [ha, hc] at h00; simp at h00

section Projection

variable {G 𝔤 : Type*} [Group G] [MulAction G 𝔤]

/-- The base change of `𝔤̃_P` along a point `e : pt → 𝔤` is the Springer fibre `P_e`. -/
theorem image_grothendieckBaseChange_point (P : Subgroup G) (𝔭 : Set 𝔤) (e : 𝔤) :
    (fun q => q.2.1) '' grothendieckBaseChange (fun _ : Unit => e) P 𝔭 = springerFiber P 𝔭 e := by
  ext y
  constructor
  · rintro ⟨⟨u, y', x⟩, ⟨hmem, hfx⟩, rfl⟩
    have hx : e = x := hfx
    subst hx
    exact hmem
  · intro hy
    exact ⟨((), y, e), ⟨hy, rfl⟩, rfl⟩

/-- For `P = B`, `𝔭 = 𝔟` the projection `π_P` is the identity of `𝔤̃`. -/
theorem grothendieckProjection_self {B : Subgroup G} {𝔟 : Set 𝔤}
    (q : grothendieckResolution B 𝔟) :
    grothendieckProjection (le_refl B) (subset_refl 𝔟) q = q := by
  obtain ⟨⟨y, x⟩, hq⟩ := q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
  rfl

end Projection

section Orbit

variable {G 𝔤 : Type*} [Group G] [MulAction G 𝔤] {P : Subgroup G} {e : 𝔤}

/-- The map `C → G/P` sends `Ad(g)e` to `gP` (`𝔭_{Ad(g)e} = Ad(g)𝔭_e`). -/
theorem ofOrbit_smul (hP : MulAction.stabilizer G e ≤ P) (g : G)
    (hg : g • e ∈ MulAction.orbit G e) : ofOrbit hP ⟨g • e, hg⟩ = (g : FlagVariety P) := by
  have h : MulAction.orbitEquivQuotientStabilizer G e ⟨g • e, hg⟩ = g := by
    rw [← Equiv.eq_symm_apply]
    exact Subtype.ext (MulAction.orbitEquivQuotientStabilizer_symm_apply (b := e) (g := g)).symm
  simp only [ofOrbit, h, Subgroup.quotientMapOfLE_apply_mk]

/-- The fibre of `C → G/P` over the base point `P` is the `P`-orbit of `e`. -/
theorem ofOrbit_eq_one_iff (hP : MulAction.stabilizer G e ≤ P) (a : MulAction.orbit G e) :
    ofOrbit hP a = ((1 : G) : FlagVariety P) ↔ (a : 𝔤) ∈ MulAction.orbit P e := by
  obtain ⟨x, hx⟩ := a
  obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.1 hx
  rw [ofOrbit_smul, QuotientGroup.eq, mul_one, inv_mem_iff]
  constructor
  · intro hg
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨p, hp⟩
    have hp' : (p : G) • e = g • e := hp
    have hs : (p : G)⁻¹ * g ∈ MulAction.stabilizer G e := by
      rw [MulAction.mem_stabilizer_iff, mul_smul, ← hp', inv_smul_smul]
    have := P.mul_mem p.2 (hP hs)
    rwa [mul_inv_cancel_left] at this

end Orbit

/-- On `Γ = ker ε` the modified action `ψ` agrees with the natural action `η`. -/
theorem springerModifiedAction_of_mem_ker {k Γ W V : Type*} [CommRing k] [Group Γ] [Monoid W]
    [AddCommGroup V] [Module k V] (η : Representation k Γ V) (ε : Γ →* ℤˣ)
    (σ : Representation k W V) (w₀ : W) (hw₀ : w₀ * w₀ = 1) (hη : ∀ γ, Commute (σ w₀) (η γ))
    (γ : Γ) (hγ : ε γ = 1) : Representation.springerModifiedAction η ε σ w₀ hw₀ hη γ = η γ := by
  simp [Representation.springerModifiedAction, hγ]

/-- With `η` trivial, `ε = id` on `Γ• = ℤˣ` and `w₀ = -1` acting by the sign, `ψ(-1) = -1`. -/
theorem springerModifiedAction_sign :
    Representation.springerModifiedAction (1 : Representation ℚ ℤˣ ℚ) (MonoidHom.id ℤˣ) signRep
      (-1) (by decide) (fun _ => Commute.one_right _) (-1) 1 = -1 := by
  simp [Representation.springerModifiedAction, signRep, show (-1 : ℤˣ) ≠ 1 by decide]

/-- The twist off `ker ε` is by `σ(w₀)`, not by the sign `ε`: with `η` and `σ` trivial
(`σ(w₀) = 1 ≠ -1`), `ε = id` on `ℤˣ` and `w₀ = -1`, `ψ(-1) = σ(w₀) η(-1) = 1`. -/
theorem springerModifiedAction_one :
    Representation.springerModifiedAction (1 : Representation ℚ ℤˣ ℚ) (MonoidHom.id ℤˣ)
      (1 : Representation ℚ ℤˣ ℚ) (-1) (by decide) (fun _ => Commute.one_left _) (-1) 1 = 1 := by
  simp [Representation.springerModifiedAction]

end SpringerFiberSanity
