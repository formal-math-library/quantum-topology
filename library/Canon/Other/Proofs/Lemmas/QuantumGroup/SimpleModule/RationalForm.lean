import Canon.Other.Proofs.Lemmas.QuantumGroup.SimpleModule.Weights
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The form of a simple module over the subfield of the parameter

A simple module of type one at a transcendental `ζ` has a basis of weight vectors in which every
element of the quantum group over `ℚ(q)` acts with coefficients in `ℚ(ζ)`.

## Main definitions

* `Canon.LusztigSpecialisation.parameterField`: the subfield `ℚ(ζ)`.
* `Canon.LusztigSpecialisation.loweringVector`: the vectors got from one vector by the `F i`.
-/

noncomputable section

open Finsupp

namespace Canon.LusztigSpecialisation

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ))
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

/-- The subfield `ℚ(ζ)`. -/
def parameterField : Subfield k := (ratHom hζ).fieldRange

lemma ratHom_mem_parameterField (c : RatFunc ℚ) : ratHom hζ c ∈ parameterField hζ := ⟨c, rfl⟩

lemma zpow_mem_parameterField (n : ℤ) : ((ζ ^ n : kˣ) : k) ∈ parameterField hζ :=
  ⟨_, map_qVar_zpow hζ n⟩

variable (D) in
/-- The product of the `F i` along a list, applied to a vector. -/
def loweringVector (v : V) : List I → V
  | [] => v
  | i :: w => genericAction D hζ V (QuantumGroup.F i) (loweringVector v w)

variable (D) in
/-- The combinations over `ℚ(ζ)` of the lowered vectors with at most `n` letters. -/
def loweringPart (v : V) (n : ℕ) : Submodule (parameterField hζ) V :=
  Submodule.span _ {z | ∃ w : List I, w.length ≤ n ∧ loweringVector D hζ v w = z}

omit [Fintype I] in
lemma smul_mem_loweringPart {v : V} {n : ℕ} {c : k} (hc : c ∈ parameterField hζ) {z : V}
    (hz : z ∈ loweringPart D hζ v n) : c • z ∈ loweringPart D hζ v n :=
  (loweringPart D hζ v n).smul_mem (⟨c, hc⟩ : parameterField hζ) hz

omit [Fintype I] in
lemma map_loweringPart {v : V} {n : ℕ} {W : Submodule (parameterField hζ) V} (T : Module.End k V)
    (h : ∀ w : List I, w.length ≤ n → T (loweringVector D hζ v w) ∈ W) {z : V}
    (hz : z ∈ loweringPart D hζ v n) : T z ∈ W := by
  induction hz using Submodule.span_induction with
  | mem z hz => obtain ⟨w, hw, rfl⟩ := hz; exact h w hw
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact W.smul_mem c ha

variable [FiniteDimensional k V]
  {top bot : I → ℤ} {v : V} (h : HasExtremeWeights D hζ (V := V) top bot v)
  (hV : IsTypeOne D ζ V)

include h hV

/-- The weight of a lowered vector. -/
lemma HasExtremeWeights.loweringVector_mem (w : List I) : loweringVector D hζ v w ∈
    weightSpace D ζ V (top - D.weightLattice.rootHom (w.map fun i => single i (1 : ℤ)).sum) := by
  induction w with
  | nil => simpa [loweringVector] using h.mem
  | cons i w ih =>
    have := genericAction_mem_weightSpace (D := D) hζ hV (x := QuantumGroup.F i)
      (ν := -single i 1) (fun j => by
        rw [QuantumGroup.K_mul_F]
        congr 3
        rw [map_neg, RootDatum.rootHom_single]
        simp [CartanDatum.rootLattice, CartanDatum.weightLattice, linearCombination_single]
        exact D.symmetrizable i j)
      ih
    rw [loweringVector, List.map_cons, List.sum_cons, map_add]
    rw [map_neg, ← sub_eq_add_neg] at this
    rwa [← sub_sub, sub_right_comm]

/-- An `E i` keeps the combinations over `ℚ(ζ)` and shortens the words. -/
lemma HasExtremeWeights.E_loweringVector (i : I) (w : List I) (n : ℕ) (hn : w.length ≤ n + 1) :
    genericAction D hζ V (QuantumGroup.E i) (loweringVector D hζ v w) ∈
      loweringPart D hζ v n := by
  induction n generalizing w with
  | zero =>
    rcases w with _ | ⟨j, _ | ⟨l, w⟩⟩
    · rw [loweringVector, h.E_eq_zero]; exact zero_mem _
    · rw [loweringVector, loweringVector, ← Module.End.mul_apply, ← map_mul]
      have hv' : v ∈ loweringPart D hζ v 0 := Submodule.subset_span ⟨[], le_rfl, rfl⟩
      rcases eq_or_ne i j with rfl | hij
      · rw [sub_eq_iff_eq_add.1 (QuantumGroup.E_mul_F_self (R := D.rootLattice) (q := qVar) i),
          map_add, LinearMap.add_apply, genericAction_smul, LinearMap.smul_apply, map_sub,
          LinearMap.sub_apply, QuantumGroup.Ki_eq, genericAction_K_apply hζ h.mem,
          genericAction_K_apply hζ h.mem, ← sub_smul, smul_smul, map_mul, Module.End.mul_apply,
          h.E_eq_zero, map_zero, add_zero]
        exact smul_mem_loweringPart hζ (mul_mem (ratHom_mem_parameterField hζ _)
          (sub_mem (zpow_mem_parameterField hζ _) (zpow_mem_parameterField hζ _))) hv'
      · rw [QuantumGroup.E_mul_F_of_ne hij, map_mul, Module.End.mul_apply, h.E_eq_zero, map_zero]
        exact zero_mem _
    · simp at hn
  | succ m ih =>
    rcases w with _ | ⟨j, w⟩
    · rw [loweringVector, h.E_eq_zero]; exact zero_mem _
    have hlen : w.length ≤ m + 1 := by simpa using hn
    have hw : loweringVector D hζ v w ∈ loweringPart D hζ v (m + 1) :=
      Submodule.subset_span ⟨w, hlen, rfl⟩
    rw [loweringVector, ← Module.End.mul_apply, ← map_mul]
    have hswap : genericAction D hζ V (QuantumGroup.F j * QuantumGroup.E i)
        (loweringVector D hζ v w) ∈ loweringPart D hζ v (m + 1) := by
      rw [map_mul, Module.End.mul_apply]
      exact map_loweringPart hζ (W := loweringPart D hζ v (m + 1)) _
        (fun w' hw' => Submodule.subset_span ⟨j :: w', by simpa, rfl⟩) (ih w hlen)
    rcases eq_or_ne i j with rfl | hij
    · rw [sub_eq_iff_eq_add.1 (QuantumGroup.E_mul_F_self (R := D.rootLattice) (q := qVar) i),
        map_add, LinearMap.add_apply, genericAction_smul, LinearMap.smul_apply, map_sub,
        LinearMap.sub_apply, QuantumGroup.Ki_eq,
        genericAction_K_apply hζ (h.loweringVector_mem hζ hV w),
        genericAction_K_apply hζ (h.loweringVector_mem hζ hV w), ← sub_smul, smul_smul]
      exact add_mem (smul_mem_loweringPart hζ (mul_mem (ratHom_mem_parameterField hζ _)
        (sub_mem (zpow_mem_parameterField hζ _) (zpow_mem_parameterField hζ _))) hw) hswap
    · rw [QuantumGroup.E_mul_F_of_ne hij]
      exact hswap

/-- A vector killed by every `E i` is a multiple of the greatest vector. -/
lemma HasExtremeWeights.mem_span_of_E_eq_zero {u : V}
    (hu : ∀ i, genericAction D hζ V (QuantumGroup.E i) u = 0) : u ∈ Submodule.span k {v} := by
  classical
  have hmem : u ∈ ⨆ μ, weightSpace D ζ V μ := by rw [show ⨆ μ, _ = _ from hV]; trivial
  obtain ⟨f, hf, rfl⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hmem
  refine Submodule.sum_mem _ fun μ _ => ?_
  rcases eq_or_ne μ top with rfl | hμ
  · exact h.mem_span _ (hf _)
  rw [h.singular μ hμ _ (hf μ) fun i => ?_]
  · exact zero_mem _
  set α := D.weightLattice.root i
  have hE : ∀ ρ, genericAction D hζ V (QuantumGroup.E i) (f ρ) ∈ weightSpace D ζ V (ρ + α) :=
    fun ρ => by
      have := genericAction_mem_weightSpace (D := D) hζ hV (x := QuantumGroup.E i)
        (ν := single i 1) (fun j => by
          rw [QuantumGroup.K_mul_E]
          congr 3
          rw [RootDatum.rootHom_single]
          simp [CartanDatum.rootLattice, CartanDatum.weightLattice, linearCombination_single]
          exact D.symmetrizable i j)
        (hf ρ)
      rwa [RootDatum.rootHom_single, one_smul] at this
  by_cases hsupp : μ ∈ f.support
  · have hsum : ∑ ρ ∈ f.support.map (addRightEmbedding α),
        genericAction D hζ V (QuantumGroup.E i) (f (ρ - α)) = 0 := by
      rw [Finset.sum_map]
      simpa [Finsupp.sum, map_sum] using hu i
    have := (iSupIndep_iff_finsetSum_eq_zero_imp_eq_zero _).1
      (iSupIndep_weightSpace (D := D) (ζ := ζ) (V := V)) _ _
      (fun ρ _ => by simpa using hE (ρ - α)) hsum (μ + α)
      (Finset.mem_map.2 ⟨μ, hsupp, rfl⟩)
    simpa using this
  · rw [Finsupp.notMem_support_iff.1 hsupp, map_zero]

/-- A functional that reads the multiple of the greatest vector. -/
lemma HasExtremeWeights.exists_topCoord : ∃ π : V →ₗ[k] k, π v = 1 ∧
    ∀ μ ≠ top, ∀ z ∈ weightSpace D ζ V μ, π z = 0 := by
  obtain ⟨s, _, b, wt, hb⟩ := exists_weightBasis D ζ V hV
  obtain ⟨a, ha⟩ : ∃ a, b.repr v a ≠ 0 := by
    by_contra! h0
    exact h.ne_zero (b.repr.map_eq_zero_iff.1 (Finsupp.ext h0))
  refine ⟨(b.repr v a)⁻¹ • b.coord a, by simp [ha], fun μ hμ z hz => ?_⟩
  have hz0 : b.repr z a = 0 := by
    by_contra hne
    exact hμ ((eq_of_repr_ne_zero hζ b hb (mem_weightSpace.1 hz).1 hne).symm.trans
      (eq_of_repr_ne_zero hζ b hb (mem_weightSpace.1 h.mem).1 ha))
  simp [hz0]

/-- Linear relations among the combinations over `ℚ(ζ)` stay relations after a `ℚ(ζ)`-linear map
to `ℚ(ζ)` is applied to their coefficients. -/
lemma HasExtremeWeights.map_relation (hD : D.IsFiniteType)
    (g : k →ₗ[parameterField hζ] parameterField hζ) :
    ∀ (n : ℕ) {ι : Type*} (s : Finset ι) (z : ι → V), (∀ j ∈ s, z j ∈ loweringPart D hζ v n) →
      ∀ c : ι → k, ∑ j ∈ s, c j • z j = 0 → ∑ j ∈ s, (g (c j) : k) • z j = 0 := by
  classical
  obtain ⟨π, hπv, hπ⟩ := h.exists_topCoord hζ hV
  have hcoord : ∀ n, ∀ y ∈ loweringPart D hζ v n, π y ∈ parameterField hζ := by
    intro n y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, -, rfl⟩ := hy
      rcases w with _ | ⟨i, w⟩
      · rw [loweringVector, hπv]; exact one_mem _
      · rw [hπ _ (fun e => ?_) _ (h.loweringVector_mem hζ hV (i :: w))]
        · exact zero_mem _
        rw [sub_eq_self] at e
        have := congrArg (fun x : I →₀ ℤ => ∑ l, x l) (hD.eq_zero_of_rootHom_eq_zero e)
        simp [Finset.sum_add_distrib, Finsupp.single_apply] at this
        have hnn : ∀ u : List I, 0 ≤ ∑ l, (u.map fun a => single a (1 : ℤ)).sum l := fun u => by
          induction u with
          | nil => simp
          | cons a u ih =>
            simp only [List.map_cons, List.sum_cons, Finsupp.add_apply, Finset.sum_add_distrib]
            simp [Finsupp.single_apply]
            omega
        have := hnn w
        omega
    | zero => rw [map_zero]; exact zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha =>
      rw [LinearMap.map_smul_of_tower, Subfield.smul_def, smul_eq_mul]; exact mul_mem c.2 ha
  intro n
  induction n with
  | zero =>
    intro ι s z hz c hc
    have hzv : ∀ j ∈ s, z j = π (z j) • v := fun j hj => by
      have hy := hz j hj
      clear hz hc
      generalize z j = y at hy ⊢
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨w, hw, rfl⟩ := hy
        rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hw), loweringVector, hπv, one_smul]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, add_smul, ← ha, ← hb]
      | smul c a _ ha => rw [LinearMap.map_smul_of_tower, smul_assoc, ← ha]
    have h0 : ∑ j ∈ s, c j * π (z j) = 0 := by simpa using congrArg π hc
    have key : ∑ j ∈ s, (g (c j) : k) * π (z j) = 0 := by
      have e : ∀ j ∈ s, (g (c j * π (z j)) : k) = (g (c j) : k) * π (z j) := fun j hj => by
        rw [show c j * π (z j) = (⟨π (z j), hcoord 0 _ (hz j hj)⟩ : parameterField hζ) • c j by
          rw [Subfield.smul_def, smul_eq_mul, mul_comm], map_smul, smul_eq_mul,
          Subfield.coe_mul, mul_comm]
      have h1 := congrArg (fun y => ((g y : parameterField hζ) : k)) h0
      simp only [map_sum, map_zero, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at h1
      rwa [Finset.sum_congr rfl e] at h1
    rw [Finset.sum_congr rfl fun j hj => show (g (c j) : k) • z j = ((g (c j) : k) * π (z j)) • v
      by rw [mul_smul, ← hzv j hj], ← Finset.sum_smul, key, zero_smul]
  | succ n ih =>
    intro ι s z hz c hc
    set u := ∑ j ∈ s, (g (c j) : k) • z j with hu
    have hE : ∀ i, genericAction D hζ V (QuantumGroup.E i) u = 0 := fun i => by
      simp only [hu, map_sum, map_smul]
      refine ih s _ (fun j hj => map_loweringPart hζ _
        (fun w hw => h.E_loweringVector hζ hV i w n hw) (hz j hj)) c ?_
      simp only [← map_smul, ← map_sum, hc, map_zero]
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.1 (h.mem_span_of_E_eq_zero hζ hV hE)
    have hπu : π u = 0 := by
      have e : ∀ j ∈ s, (g (c j * π (z j)) : k) = (g (c j) : k) * π (z j) := fun j hj => by
        rw [show c j * π (z j) = (⟨π (z j), hcoord _ _ (hz j hj)⟩ : parameterField hζ) • c j by
          rw [Subfield.smul_def, smul_eq_mul, mul_comm], map_smul, smul_eq_mul,
          Subfield.coe_mul, mul_comm]
      have h0 : ∑ j ∈ s, c j * π (z j) = 0 := by simpa using congrArg π hc
      have h1 := congrArg (fun y => ((g y : parameterField hζ) : k)) h0
      simp only [map_sum, map_zero, ZeroMemClass.coe_zero, AddSubmonoidClass.coe_finsetSum] at h1
      rw [Finset.sum_congr rfl e] at h1
      simpa [hu] using h1
    have hb0 : b = 0 := by simpa [← hb, hπv] using hπu
    rw [← hb, hb0, zero_smul]

/-- The combinations over `ℚ(ζ)` of the lowered vectors are stable under `U_q(g)`. -/
lemma HasExtremeWeights.genericAction_mem_span (x : GenericQuantumGroup D) :
    ∀ y ∈ Submodule.span (parameterField hζ) (Set.range (loweringVector D hζ v)),
      genericAction D hζ V x y ∈
        Submodule.span (parameterField hζ) (Set.range (loweringVector D hζ v)) := by
  set S := Set.range (loweringVector D hζ v) with hS
  set Q : Submodule (parameterField hζ) V := Submodule.span _ S with hQ
  have hle : ∀ n, loweringPart D hζ v n ≤ Q := fun n =>
    Submodule.span_mono fun _ ⟨w, _, e⟩ => ⟨w, e⟩
  have hx : x ∈ Algebra.adjoin (RatFunc ℚ)
      (Set.range (QuantumGroup.E (R := D.rootLattice) (q := qVar)) ∪
        Set.range QuantumGroup.F ∪ Set.range QuantumGroup.K) := by
    rw [QuantumGroup.adjoin_generators]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem a ha =>
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      rcases ha with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
      · exact hle _ (h.E_loweringVector hζ hV i w w.length (Nat.le_succ _))
      · exact Submodule.subset_span ⟨i :: w, rfl⟩
      · rw [genericAction_K_apply hζ (h.loweringVector_mem hζ hV w)]
        exact Q.smul_mem (⟨_, zpow_mem_parameterField hζ _⟩ : parameterField hζ)
          (Submodule.subset_span ⟨w, rfl⟩)
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | smul c a _ ha => rw [LinearMap.map_smul_of_tower]; exact Q.smul_mem c ha
  | algebraMap c =>
    intro y hy
    rw [Algebra.algebraMap_eq_smul_one, genericAction_smul, map_one, LinearMap.smul_apply]
    exact Q.smul_mem (⟨_, ratHom_mem_parameterField hζ c⟩ : parameterField hζ) hy
  | add a b _ _ ha hb => intro y hy; rw [map_add]; exact add_mem (ha y hy) (hb y hy)
  | mul a b _ _ ha hb => intro y hy; rw [map_mul]; exact ha _ (hb y hy)

/-- The lowered vectors span the module. -/
lemma HasExtremeWeights.span_loweringVector :
    Submodule.span k (Set.range (loweringVector D hζ v)) = ⊤ := by
  set S := Set.range (loweringVector D hζ v) with hS
  set U := Submodule.span k S
  have hU : ∀ (x : LusztigSpecialisation D ζ), ∀ y ∈ U, x • y ∈ U := by
    intro x
    have hx : x ∈ Submodule.span k (Set.range (ofForm D ζ)) := by
      rw [span_range_ofForm]; trivial
    induction hx using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨u, rfl⟩ := ha
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        rw [← genericAction_coe hζ]
        have := h.genericAction_mem_span hζ hV (u : GenericQuantumGroup D) y
          (Submodule.subset_span hy)
        exact (Submodule.span_le_restrictScalars (parameterField hζ) k S) this
      | zero => simp
      | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
      | smul c a _ ha => rw [smul_comm]; exact U.smul_mem c ha
    | zero => simp
    | add a b _ _ ha hb => intro y hy; rw [add_smul]; exact add_mem (ha y hy) (hb y hy)
    | smul c a _ ha => intro y hy; rw [smul_assoc]; exact U.smul_mem c (ha y hy)
  refine eq_top_iff.2 fun y _ => ?_
  have hy : y ∈ Submodule.span (LusztigSpecialisation D ζ) {v} := by
    rw [h.span_eq_top]; trivial
  obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact hU x v (Submodule.subset_span ⟨[], rfl⟩)

/-- A basis of weight vectors in which `U_q(g)` acts with coefficients in `ℚ(ζ)`. -/
theorem HasExtremeWeights.exists_rationalBasis (hD : D.IsFiniteType) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k V),
      (∀ i, ∃ μ, b i ∈ weightSpace D ζ V μ) ∧
      ∀ (x : GenericQuantumGroup D) (i j : Fin d),
        b.repr (genericAction D hζ V x (b i)) j ∈ parameterField hζ := by
  classical
  set S := Set.range (loweringVector D hζ v) with hS
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective
    (Algebra.linearMap (parameterField hζ) k)
    (LinearMap.ker_eq_bot.2 fun a b e => Subtype.ext e)
  set Q : Submodule (parameterField hζ) V := Submodule.span _ S with hQ
  have hstable := h.genericAction_mem_span hζ hV
  have hspan : Submodule.span k S = ⊤ := h.span_loweringVector hζ hV
  obtain ⟨s, hsS, hsp, hli⟩ := exists_linearIndependent k S
  let b₀ := Module.Basis.mk hli (by rw [Subtype.range_coe, hsp, hspan])
  have : Finite s := hli.finite
  have : Fintype s := Fintype.ofFinite s
  choose word hword using fun a : s => hsS a.2
  have hrepr : ∀ y ∈ Q, ∀ a, b₀.repr y a ∈ parameterField hζ := by
    intro y hy a
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨w, rfl⟩ := hy
      set y := loweringVector D hζ v w
      let z : Option s → V := fun o => o.elim y fun a => b₀ a
      let c : Option s → k := fun o => o.elim (-1) fun a => b₀.repr y a
      have hrel : ∑ o, c o • z o = 0 := by
        rw [Fintype.sum_option]
        simp only [c, z, Option.elim_none, Option.elim_some]
        rw [b₀.sum_repr]
        simp
      have hsum := h.map_relation hζ hV hD g
        (max w.length (Finset.univ.sup fun a => (word a).length)) Finset.univ z (fun o _ => by
          rcases o with _ | a
          · exact Submodule.subset_span ⟨w, le_max_left _ _, rfl⟩
          · exact Submodule.subset_span ⟨word a, le_max_of_le_right
              (Finset.le_sup (f := fun a => (word a).length) (Finset.mem_univ a)),
              by simp [z, b₀, hword]⟩) c hrel
      have hg1 : (g (-1) : k) = -1 := by
        have := LinearMap.congr_fun hg (-1)
        simp only [LinearMap.comp_apply, Algebra.linearMap_apply, map_neg, map_one,
          LinearMap.id_apply] at this
        rw [map_neg, this]; simp
      rw [Fintype.sum_option] at hsum
      simp only [c, z, Option.elim_none, Option.elim_some, hg1, neg_smul, one_smul,
        neg_add_eq_sub, sub_eq_zero] at hsum
      have e := congrArg (fun y => b₀.repr y a) hsum
      simp only [b₀.repr_sum_self] at e
      rw [← e]
      exact SetLike.coe_mem _
    | zero => simp
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | smul c p _ hp =>
      rw [show c • p = (c : k) • p from rfl, map_smul]
      exact mul_mem c.2 hp
  let e := Fintype.equivFin s
  refine ⟨Fintype.card s, b₀.reindex e, fun i => ?_, fun x i j => ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.mk_apply, ← hword]
    exact ⟨_, h.loweringVector_mem hζ hV _⟩
  · rw [Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
    refine hrepr _ (hstable x _ ?_) _
    rw [Module.Basis.mk_apply]
    exact Submodule.subset_span (hsS (e.symm i).2)

end Canon.LusztigSpecialisation

end
