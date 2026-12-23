import Canon.ToricCode.NoisyMemory
import Canon.CombinatorialMap.Chain.Sanity
import Canon.CombinatorialMap.Witnesses.SquareTorus
import Canon.Lemmas.Checks.ToricCode.NoiseChannel
import Canon.Lemmas.Checks.ToricCode.PauliError
import Canon.Lemmas.ToricCode.Operators
import Canon.Quantum.Stabilizer.Sanity
import Canon.ToricCode.Sanity
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finiteness
import Mathlib.Probability.Distributions.SetBernoulli

/-!
# Tests for the toric code as a noisy memory

The stabilizer group is the abelian group of the products of `σˣ` on coboundaries and `σᶻ` on
boundaries, its code space is that of the toric code, and the logical errors are the pairs of a
cocycle and a cycle that are not both trivial. A syndrome is `1` exactly at the anticommuting
checks; an error shows in the rounds after it, a faulty check only in its own round. Decoders
exist, a decoder that answers zero is none, and at `p = 0` the failure probability is `0` or `1`
according to the answer to the empty record.
-/

namespace ToricCode

namespace NoisyMemorySanity

open CombinatorialMapB Quantum Quantum.StabilizerTest

variable {ι : Type*} [Fintype ι]

/-! ### Independent errors -/

/-- Property: the weights of all configurations add up to one, for every `p`. -/
theorem sum_bernoulliWeight [DecidableEq ι] (p : ℝ) :
    ∑ b : ι → ZMod 2, bernoulliWeight p b = 1 := by
  simp only [bernoulliWeight]
  rw [← Fintype.prod_sum (fun (_ : ι) (a : ZMod 2) => if a = 0 then 1 - p else p)]
  refine Finset.prod_eq_one fun i _ => ?_
  show ∑ a : Fin 2, (if (a : ZMod 2) = 0 then 1 - p else p) = 1
  simp

/-- Property: for `p` in `[0, 1]` the weights are not negative. -/
theorem bernoulliWeight_nonneg {p : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (b : ι → ZMod 2) :
    0 ≤ bernoulliWeight p b :=
  Finset.prod_nonneg fun i _ => by split_ifs <;> linarith

/-- Value: exactly one error among three places has probability `p (1 - p)²`. -/
theorem bernoulliWeight_three (p : ℝ) :
    bernoulliWeight p (![1, 0, 0] : Fin 3 → ZMod 2) = p * (1 - p) * (1 - p) := by
  simp [bernoulliWeight, Fin.prod_univ_three]

/-- Value: without noise only the empty configuration has positive weight, which is `1`. -/
theorem bernoulliWeight_zero (b : ι → ZMod 2) [Decidable (b = 0)] :
    bernoulliWeight (0 : ℝ) b = if b = 0 then 1 else 0 := by
  split_ifs with h
  · simp [bernoulliWeight, h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- Link: for `p` in `[0, 1]` this is the distribution of Mathlib's random set to which every place
belongs with probability `p`, independently of the others. -/
theorem setBernoulli_singleton (p : unitInterval) (b : ι → ZMod 2) :
    (ProbabilityTheory.setBernoulli Set.univ p).real {{i | b i = 1}} = bernoulliWeight p b := by
  classical
  have hb : ∀ i, b i = 1 ↔ ¬b i = 0 := fun i => by
    generalize b i = a
    revert a
    decide
  rw [ProbabilityTheory.setBernoulli_real_singleton p (Set.subset_univ _) Set.finite_univ,
    bernoulliWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm,
    ← Set.compl_eq_univ_sdiff, Set.ncard_eq_toFinset_card', Set.ncard_eq_toFinset_card']
  congr 3 <;> ext i <;> simp [hb]

/-! ### The stabilizer group and the logical errors -/

variable (L : ℕ) [NeZero L]

/-- The pairs of a coboundary of vertices and a boundary of faces. -/
noncomputable def trivialPairs : Submodule (ZMod 2) (EdgeChain L × EdgeChain L) :=
  (squareTorus L).dual.boundaries.prod (squareTorus L).boundaries

/-- A chain bounds exactly when it is a sum of boundaries of squares. -/
theorem boundaries_squareTorus :
    (squareTorus L).boundaries = Submodule.span (ZMod 2) (Set.range (faceVec L)) := by
  rw [boundaries]
  exact congrArg (fun f => Submodule.span (ZMod 2) (Set.range f))
    (funext (squareTorus_dual_star L))

/-- A chain cobounds exactly when it is a sum of stars. -/
theorem dual_boundaries_squareTorus :
    (squareTorus L).dual.boundaries = Submodule.span (ZMod 2) (Set.range (starVec L)) := by
  rw [boundaries]
  refine congrArg (fun f => Submodule.span (ZMod 2) (Set.range f)) (funext fun s => ?_)
  exact (ChainTest.dual_dual_star (squareTorus L) s).trans (squareTorus_star L s)

/-- The boundary at a vertex is the pairing with its star. -/
theorem boundary_apply (z : EdgeChain L) (s : ZMod L × ZMod L) :
    (squareTorus L).boundary z s = starVec L s ⬝ᵥ z := by
  rw [boundary, Matrix.mulVecLin_apply]
  exact congrArg (· ⬝ᵥ z) (squareTorus_star L s)

/-- The coboundary at a face is the pairing with its boundary. -/
theorem dual_boundary_apply (x : EdgeChain L) (f : ZMod L × ZMod L) :
    (squareTorus L).dual.boundary x f = faceVec L f ⬝ᵥ x := by
  rw [boundary, Matrix.mulVecLin_apply]
  exact congrArg (· ⬝ᵥ x) (squareTorus_dual_star L f)

/-- A boundary pairs evenly with a coboundary. -/
theorem dotProduct_eq_zero {a b : EdgeChain L} (ha : a ∈ (squareTorus L).boundaries)
    (hb : b ∈ (squareTorus L).dual.boundaries) : a ⬝ᵥ b = 0 := by
  rw [boundaries_squareTorus] at ha
  rw [dual_boundaries_squareTorus] at hb
  induction hb using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨s, rfl⟩ := hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨f, rfl⟩ := ha
      rw [dotProduct_comm, starVec_dotProduct_faceVec]
    | zero => exact zero_dotProduct _
    | add x y _ _ hx hy => rw [add_dotProduct, hx, hy, add_zero]
    | smul c x _ hx => rw [smul_dotProduct, hx, smul_zero]
  | zero => exact dotProduct_zero _
  | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
  | smul c x _ hx => rw [dotProduct_smul, hx, smul_zero]

/-- Trivial pairs pair evenly with each other. -/
theorem trivialPairs_isotropic :
    ∀ v ∈ trivialPairs L, ∀ w ∈ trivialPairs L, v.2 ⬝ᵥ w.1 = 0 :=
  fun _ hv _ hw => dotProduct_eq_zero L hv.2 hw.1

/-- The operator `X(x) Z(z)` of a pair of chains. -/
theorem coe_pauliOp_zero (x z : EdgeChain L) :
    ((pauliOp 0 x z : unitary _) : QubitSpace _ →L[ℂ] QubitSpace _) =
      pauliXString x * pauliZString z := by
  rw [coe_pauliOp, pow_zero, one_smul]

/-- A star operator is the operator of the pair of its star and zero. -/
theorem coe_pauliOp_starVec (s : ZMod L × ZMod L) :
    ((pauliOp 0 (starVec L s) 0 : unitary _) : QubitSpace _ →L[ℂ] QubitSpace _) =
      vertexOp L s := by
  rw [coe_pauliOp_zero, Quantum.pauliZString_zero, mul_one, vertexOp_eq_pauliXString]

/-- A plaquette operator is the operator of the pair of zero and its boundary. -/
theorem coe_pauliOp_faceVec (f : ZMod L × ZMod L) :
    ((pauliOp 0 0 (faceVec L f) : unitary _) : QubitSpace _ →L[ℂ] QubitSpace _) =
      plaquetteOp L f := by
  rw [coe_pauliOp_zero, Quantum.pauliXString_zero, one_mul, plaquetteOp_eq_pauliZString]

/-- The stabilizer group is the group of the operators of the trivial pairs, with phase `1`. -/
theorem stabilizerGroup_eq :
    stabilizerGroup L = plainGroup (trivialPairs L) (trivialPairs_isotropic L) := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ?_
  · rintro u (⟨s, hs⟩ | ⟨f, hf⟩)
    · refine ⟨(starVec L s, 0), ⟨?_, zero_mem _⟩, Subtype.ext ?_⟩
      · rw [dual_boundaries_squareTorus]
        exact Submodule.subset_span ⟨s, rfl⟩
      · exact hs.trans (coe_pauliOp_starVec L s).symm
    · refine ⟨(0, faceVec L f), ⟨zero_mem _, ?_⟩, Subtype.ext ?_⟩
      · rw [boundaries_squareTorus]
        exact Submodule.subset_span ⟨f, rfl⟩
      · exact hf.trans (coe_pauliOp_faceVec L f).symm
  · rintro _ ⟨⟨x, z⟩, ⟨hx, hz⟩, rfl⟩
    have hX : pauliOp 0 x 0 ∈ stabilizerGroup L := by
      clear hz
      change x ∈ (squareTorus L).dual.boundaries at hx
      rw [dual_boundaries_squareTorus] at hx
      induction hx using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨s, rfl⟩ := hb
        exact Subgroup.subset_closure (Or.inl ⟨s, coe_pauliOp_starVec L s⟩)
      | zero => rw [pauliOp_zero]; exact one_mem _
      | add a b _ _ ha hb =>
        have := mul_mem ha hb
        simpa [pauliOp_mul] using this
      | smul c a _ ha =>
        rcases bit_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul, pauliOp_zero]
          exact one_mem _
        · rwa [one_smul]
    have hZ : pauliOp 0 0 z ∈ stabilizerGroup L := by
      clear hx hX
      change z ∈ (squareTorus L).boundaries at hz
      rw [boundaries_squareTorus] at hz
      induction hz using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨f, rfl⟩ := hb
        exact Subgroup.subset_closure (Or.inr ⟨f, coe_pauliOp_faceVec L f⟩)
      | zero => rw [pauliOp_zero]; exact one_mem _
      | add a b _ _ ha hb =>
        have := mul_mem ha hb
        simpa [pauliOp_mul] using this
      | smul c a _ ha =>
        rcases bit_eq_zero_or_one c with rfl | rfl
        · rw [zero_smul, pauliOp_zero]
          exact one_mem _
        · rwa [one_smul]
    simpa [pauliOp_mul] using mul_mem hX hZ

/-- Property: the stabilizer group is abelian, consists of Pauli operators and omits `-1`. -/
theorem isStabilizerGroup_stabilizerGroup : IsStabilizerGroup (stabilizerGroup L) := by
  rw [stabilizerGroup_eq]
  exact isStabilizerGroup_plainGroup _ _

/-- Link: the code space of the stabilizer group is the code space of the toric code. -/
theorem stabilizerCodeSpace_stabilizerGroup :
    stabilizerCodeSpace (stabilizerGroup L) = codeSpace L := by
  ext ψ
  rw [StabilizerTest.mem_codeSpace_iff]
  constructor
  · intro h
    refine ⟨fun s => ?_, fun f => ?_⟩
    · have := h _ (Subgroup.subset_closure (Or.inl ⟨s, coe_pauliOp_starVec L s⟩))
      rwa [coe_pauliOp_starVec] at this
    · have := h _ (Subgroup.subset_closure (Or.inr ⟨f, coe_pauliOp_faceVec L f⟩))
      rwa [coe_pauliOp_faceVec] at this
  · rintro ⟨hx, hz⟩ u hu
    induction hu using Subgroup.closure_induction with
    | mem u hu =>
      rcases hu with ⟨s, hs⟩ | ⟨f, hf⟩
      · rw [hs]; exact hx s
      · rw [hf]; exact hz f
    | one => rfl
    | mul a b _ _ ha hb => rw [Submonoid.coe_mul, mul_apply_eq_comp, hb, ha]
    | inv a _ ha =>
      conv_lhs => rw [← ha]
      rw [← mul_apply_eq_comp, ← Submonoid.coe_mul, inv_mul_cancel]
      rfl

/-- Value: the code space of the stabilizer group has dimension `4`: two encoded qubits. -/
theorem finrank_stabilizerCodeSpace :
    Module.finrank ℂ (stabilizerCodeSpace (stabilizerGroup L)) = 4 := by
  rw [stabilizerCodeSpace_stabilizerGroup, ToricCode.finrank_codeSpace]

/-- The stars of all vertices cover every edge twice, and so do the boundaries of all faces. -/
theorem sum_starVec_faceVec : ∑ s, starVec L s = 0 ∧ ∑ f, faceVec L f = 0 := by
  constructor <;> funext e <;> obtain ⟨x, y, d⟩ := e <;> revert d <;>
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
  · rw [Finset.sum_apply]
    simp_rw [starVec_eq_coboundary, coboundary_apply_zero]
    simp [Finset.sum_add_distrib, Pi.single_apply, ZModModule.add_self]
  · rw [Finset.sum_apply]
    simp_rw [starVec_eq_coboundary, coboundary_apply_one]
    simp [Finset.sum_add_distrib, Pi.single_apply, ZModModule.add_self]
  · rw [Finset.sum_apply]
    simp_rw [faceVec_apply_zero]
    simp [Finset.sum_add_distrib, ZModModule.add_self]
  · rw [Finset.sum_apply]
    simp_rw [faceVec_apply_one]
    simp [Finset.sum_add_distrib, ZModModule.add_self]

/-- Property: the product of all star operators is the identity, and so is that of all plaquette
operators. -/
theorem prod_checks_eq_one :
    ((Finset.univ.toList.map (vertexOp L)).prod = 1) ∧
      (Finset.univ.toList.map (plaquetteOp L)).prod = 1 := by
  have hx : ∀ l : List (ZMod L × ZMod L),
      (l.map (vertexOp L)).prod = pauliXString (l.map (starVec L)).sum := by
    intro l
    induction l with
    | nil => simp [Quantum.pauliXString_zero]
    | cons a l ih => simp [ih, vertexOp_eq_pauliXString, Quantum.pauliXString_mul]
  have hz : ∀ l : List (ZMod L × ZMod L),
      (l.map (plaquetteOp L)).prod = pauliZString (l.map (faceVec L)).sum := by
    intro l
    induction l with
    | nil => simp [Quantum.pauliZString_zero]
    | cons a l ih => simp [ih, plaquetteOp_eq_pauliZString, Quantum.pauliZString_mul]
  constructor
  · rw [hx, Finset.sum_map_toList, (sum_starVec_faceVec L).1, Quantum.pauliXString_zero]
  · rw [hz, Finset.sum_map_toList, (sum_starVec_faceVec L).2, Quantum.pauliZString_zero]

/-- Independence of the checks but for the two products: the stars, and likewise the boundaries of
the faces, span a space of dimension `L² - 1`. -/
theorem finrank_checkSpan :
    Module.finrank (ZMod 2) (squareTorus L).dual.boundaries = L ^ 2 - 1 ∧
      Module.finrank (ZMod 2) (squareTorus L).boundaries = L ^ 2 - 1 := by
  rw [dual_boundaries_squareTorus, boundaries_squareTorus]
  have key : ∀ v : ZMod L × ZMod L → EdgeChain L, ∑ a, v a = 0 →
      (∀ c : ZMod L × ZMod L → ZMod 2, ∑ a, c a • v a = 0 → ∀ a, c a = c 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = L ^ 2 - 1 := by
    intro v h1 hconst
    have hker : LinearMap.ker (Fintype.linearCombination (ZMod 2) v) =
        Submodule.span (ZMod 2) {(1 : ZMod L × ZMod L → ZMod 2)} := by
      refine le_antisymm (fun c hc => ?_) ((Submodule.span_singleton_le_iff_mem _ _).2 ?_)
      · rw [LinearMap.mem_ker, Fintype.linearCombination_apply] at hc
        exact Submodule.mem_span_singleton.2 ⟨c 0, funext fun a => by simp [hconst c hc a]⟩
      · simp [Fintype.linearCombination_apply, h1]
    have h := LinearMap.finrank_range_add_finrank_ker (Fintype.linearCombination (ZMod 2) v)
    rw [hker, finrank_span_singleton one_ne_zero, Module.finrank_pi,
      Fintype.range_linearCombination, Fintype.card_prod, ZMod.card, ← sq] at h
    omega
  constructor
  · refine key _ (sum_starVec_faceVec L).1 fun c hc a => ?_
    have h0 : ∀ x y, c (x + 1, y) + c (x, y) = 0 := fun x y => by
      have := congrFun hc (x, y, 0)
      simpa [Finset.sum_apply, starVec_eq_coboundary, coboundary_apply_zero, mul_add,
        Finset.sum_add_distrib, Pi.single_apply] using this
    have h1 : ∀ x y, c (x, y + 1) + c (x, y) = 0 := fun x y => by
      have := congrFun hc (x, y, 1)
      simpa [Finset.sum_apply, starVec_eq_coboundary, coboundary_apply_one, mul_add,
        Finset.sum_add_distrib, Pi.single_apply] using this
    obtain ⟨x, y⟩ := a
    rw [eq_of_shift_invariant (fun b => c (x, b)) (fun b => CharTwo.add_eq_zero.1 (h1 x b)) y]
    exact eq_of_shift_invariant (fun b => c (b, 0)) (fun b => CharTwo.add_eq_zero.1 (h0 b 0)) x
  · refine key _ (sum_starVec_faceVec L).2 fun c hc a => ?_
    have h0 : ∀ x y, c (x, y) + c (x, y - 1) = 0 := fun x y => by
      have := congrFun hc (x, y, 0)
      simpa [Finset.sum_apply, faceVec_apply_zero, mul_add, Finset.sum_add_distrib] using this
    have h1 : ∀ x y, c (x, y) + c (x - 1, y) = 0 := fun x y => by
      have := congrFun hc (x, y, 1)
      simpa [Finset.sum_apply, faceVec_apply_one, mul_add, Finset.sum_add_distrib] using this
    obtain ⟨x, y⟩ := a
    rw [eq_of_shift_invariant (fun b => c (x, b)) (fun b => by
      have := CharTwo.add_eq_zero.1 (h0 x (b + 1)); rwa [add_sub_cancel_right] at this) y]
    exact eq_of_shift_invariant (fun b => c (b, 0)) (fun b => by
      have := CharTwo.add_eq_zero.1 (h1 (b + 1) 0); rwa [add_sub_cancel_right] at this) x

/-- Value: the stabilizer group has `2 ^ (2 (L² - 1))` elements, so that apart from the two
products there is no relation among the checks. -/
theorem card_stabilizerGroup : Nat.card (stabilizerGroup L) = 2 ^ (2 * (L ^ 2 - 1)) := by
  rw [stabilizerGroup_eq]
  have hbij : Nat.card (plainGroup (trivialPairs L) (trivialPairs_isotropic L)) =
      Nat.card (trivialPairs L) := by
    refine (Nat.card_eq_of_bijective (fun v => ⟨pauliOp 0 v.1.1 v.1.2, v.1, v.2, rfl⟩) ⟨?_, ?_⟩).symm
    · intro v w h
      obtain ⟨-, h1, h2⟩ := (pauliOp_eq_iff _ _ _ _ _ _).1 (congrArg Subtype.val h)
      exact Subtype.ext (Prod.ext h1 h2)
    · rintro ⟨u, v, hv, rfl⟩
      exact ⟨⟨v, hv⟩, rfl⟩
  have hprod : Nat.card (trivialPairs L) =
      Nat.card ((squareTorus L).dual.boundaries × (squareTorus L).boundaries) :=
    Nat.card_congr (Equiv.Set.prod _ _)
  rw [hbij, hprod, Nat.card_prod,
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (squareTorus L).dual.boundaries),
    Module.natCard_eq_pow_finrank (K := ZMod 2) (V := (squareTorus L).boundaries), Nat.card_zmod,
    (finrank_checkSpan L).1, (finrank_checkSpan L).2, ← pow_add, two_mul]

/-- Property: the logical errors are the pairs of a chain without coboundary and a chain without
boundary of which at least one is not trivial in homology. -/
theorem isLogicalError_iff (P : EdgeChain L × EdgeChain L) :
    IsLogicalError L P ↔
      (squareTorus L).dual.boundary P.1 = 0 ∧ (squareTorus L).boundary P.2 = 0 ∧
        ¬(P.1 ∈ (squareTorus L).dual.boundaries ∧ P.2 ∈ (squareTorus L).boundaries) := by
  obtain ⟨x, z⟩ := P
  constructor
  · rintro ⟨u, hu, -, hcomm, hnot⟩
    have hu' : u = pauliOp 0 x z := Subtype.ext (hu.trans (coe_pauliOp_zero L x z).symm)
    subst hu'
    refine ⟨funext fun f => ?_, funext fun s => ?_, fun h => hnot ⟨0, pauliOp 0 x z, ?_, ?_⟩⟩
    · have := (commute_pauliOp_iff _ _ _ _ _ _).1
        (hcomm _ (Subgroup.subset_closure (Or.inr ⟨f, coe_pauliOp_faceVec L f⟩)))
      rw [dual_boundary_apply, Pi.zero_apply, ← this, dotProduct_zero, zero_add]
    · have := (commute_pauliOp_iff _ _ _ _ _ _).1
        (hcomm _ (Subgroup.subset_closure (Or.inl ⟨s, coe_pauliOp_starVec L s⟩)))
      rw [boundary_apply, Pi.zero_apply, ← this, zero_dotProduct, add_zero, dotProduct_comm]
    · rw [stabilizerGroup_eq]
      exact ⟨(x, z), h, rfl⟩
    · rw [pow_zero, one_smul]
  · rintro ⟨hx, hz, hnot⟩
    refine ⟨pauliOp 0 x z, coe_pauliOp_zero L x z, pauliOp_mem _ _ _, fun s hs => ?_, ?_⟩
    · induction hs using Subgroup.closure_induction with
      | mem u hu =>
        rcases hu with ⟨s, hs⟩ | ⟨f, hf⟩
        · rw [Subtype.ext (hs.trans (coe_pauliOp_starVec L s).symm), commute_pauliOp_iff,
            zero_dotProduct, add_zero, dotProduct_comm, ← boundary_apply]
          exact congrFun hz s
        · rw [Subtype.ext (hf.trans (coe_pauliOp_faceVec L f).symm), commute_pauliOp_iff,
            dotProduct_zero, zero_add, ← dual_boundary_apply]
          exact congrFun hx f
      | one => exact Commute.one_right _
      | mul a b _ _ ha hb => exact ha.mul_right hb
      | inv a _ ha => exact ha.inv_right
    · rintro ⟨a, s, hs, he⟩
      rw [stabilizerGroup_eq] at hs
      obtain ⟨⟨x', z'⟩, hv, rfl⟩ := hs
      have : pauliOp 0 x z = pauliOp a x' z' := Subtype.ext (by
        rw [he, coe_pauliOp_zero, coe_pauliOp])
      obtain ⟨-, rfl, rfl⟩ := (pauliOp_eq_iff _ _ _ _ _ _).1 this
      exact hnot hv

/-! ### Examples and non-examples of logical errors -/

/-- Chains that bound pair evenly with every chain without coboundary. -/
theorem dotProduct_eq_zero_of_cocycle {a x : EdgeChain L} (ha : a ∈ (squareTorus L).boundaries)
    (hx : (squareTorus L).dual.boundary x = 0) : a ⬝ᵥ x = 0 := by
  rw [boundaries_squareTorus] at ha
  induction ha using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨f, rfl⟩ := ha
    rw [← dual_boundary_apply]
    exact congrFun hx f
  | zero => exact zero_dotProduct _
  | add u v _ _ hu hv => rw [add_dotProduct, hu, hv, add_zero]
  | smul c u _ hu => rw [smul_dotProduct, hu, smul_zero]

/-- Example: phase flips along a row of horizontal edges are a logical error. -/
theorem isLogicalError_rowLoop (y₀ : ZMod L) : IsLogicalError L (0, rowLoop y₀) := by
  refine (isLogicalError_iff L _).2 ⟨map_zero _, funext fun s => ?_, fun h => ?_⟩
  · rw [boundary_apply, dotProduct_comm, rowLoop_dotProduct, starVec_eq_coboundary,
      rowSum_coboundary, Pi.zero_apply]
  · have h1 := dotProduct_eq_zero_of_cocycle L h.2 (x := loopH 0)
      (funext fun f => by
        rw [dual_boundary_apply, Pi.zero_apply]
        exact (isCocycle_iff_faceVec_dotProduct L (loopH 0)).1 (isCocycle_loopH 0) f)
    rw [rowLoop_dotProduct, rowSum_loopH] at h1
    exact one_ne_zero h1

/-- Non-example: a product of stabilizer generators is no logical error. -/
theorem not_isLogicalError_of_mem {P : EdgeChain L × EdgeChain L}
    (h₁ : P.1 ∈ (squareTorus L).dual.boundaries) (h₂ : P.2 ∈ (squareTorus L).boundaries) :
    ¬IsLogicalError L P :=
  fun h => ((isLogicalError_iff L P).1 h).2.2 ⟨h₁, h₂⟩

/-- Non-example: a single phase flip is detected and so is no logical error, for `L ≥ 2`. -/
theorem not_isLogicalError_single (hL : 2 ≤ L) :
    ¬IsLogicalError L (0, Pi.single (0, 0, 0) 1) := by
  intro h
  have := congrFun ((isLogicalError_iff L _).1 h).2.1 (0, 0)
  rw [boundary_apply, dotProduct_single, mul_one, Pi.zero_apply] at this
  exact (starVec_apply_zero_eq_zero_iff L hL (0, 0) 0 0).1 this (Or.inl rfl)

/-- Property: multiplying by stabilizer elements does not change whether an error is logical. -/
theorem isLogicalError_add_iff {Q : EdgeChain L × EdgeChain L} (hQ : Q ∈ trivialPairs L)
    (P : EdgeChain L × EdgeChain L) : IsLogicalError L (P + Q) ↔ IsLogicalError L P := by
  have h1 : (squareTorus L).dual.boundary Q.1 = 0 := funext fun f => by
    rw [dual_boundary_apply, Pi.zero_apply]
    exact dotProduct_eq_zero L (by rw [boundaries_squareTorus]; exact Submodule.subset_span ⟨f, rfl⟩)
      hQ.1
  have h2 : (squareTorus L).boundary Q.2 = 0 := funext fun t => by
    rw [boundary_apply, Pi.zero_apply, dotProduct_comm]
    exact dotProduct_eq_zero L hQ.2
      (by rw [dual_boundaries_squareTorus]; exact Submodule.subset_span ⟨t, rfl⟩)
  rw [isLogicalError_iff, isLogicalError_iff]
  simp only [Prod.fst_add, Prod.snd_add, map_add, h1, h2, add_zero,
    Submodule.add_mem_iff_left _ hQ.1, Submodule.add_mem_iff_left _ hQ.2]

/-! ### Syndromes and records -/

variable {T : ℕ}

/-- Property: a check is recorded as `0` exactly when the operator commutes with it. -/
theorem syndrome_eq_zero_iff (P : EdgeChain L × EdgeChain L) (v : ZMod L × ZMod L) :
    (syndrome L P (Sum.inl v) = 0 ↔
        Commute (pauliXString P.1 * pauliZString P.2) (vertexOp L v)) ∧
      (syndrome L P (Sum.inr v) = 0 ↔
        Commute (pauliXString P.1 * pauliZString P.2) (plaquetteOp L v)) := by
  have key : ∀ a b : unitary (QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ]
      QubitSpace (ZMod L × ZMod L × Fin 2)), Commute a b ↔
      Commute (a : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2))
        (b : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2)) :=
    fun a b => by
    simp only [Commute, SemiconjBy, Subtype.ext_iff, Submonoid.coe_mul]
  constructor
  · rw [← coe_pauliOp_zero, ← coe_pauliOp_starVec, ← key, commute_pauliOp_iff, zero_dotProduct,
      add_zero, dotProduct_comm, ← boundary_apply]
    rfl
  · rw [← coe_pauliOp_zero, ← coe_pauliOp_faceVec, ← key, commute_pauliOp_iff, dotProduct_zero,
      zero_add, ← dual_boundary_apply]
    rfl

/-- Value: a phase flip on a horizontal edge is seen by the two star operators at its ends and by
no plaquette operator, for `L ≥ 2`. -/
theorem syndrome_single (hL : 2 ≤ L) (x y : ZMod L) :
    syndrome L (0, Pi.single (x, y, 0) 1) (Sum.inl (x, y)) = 1 ∧
      syndrome L (0, Pi.single (x, y, 0) 1) (Sum.inl (x + 1, y)) = 1 ∧
        ∀ f, syndrome L (0, Pi.single (x, y, 0) 1) (Sum.inr f) = 0 := by
  have h0 : (1 : ZMod L) ≠ 0 := fun h => add_one_ne_self L hL x (by rw [h, add_zero])
  refine ⟨?_, ?_, fun f => ?_⟩
  · show (squareTorus L).boundary _ _ = 1
    rw [boundary_apply, dotProduct_single, mul_one, starVec_apply_zero]
    simp [h0]
  · show (squareTorus L).boundary _ _ = 1
    rw [boundary_apply, dotProduct_single, mul_one, starVec_apply_zero]
    simp [h0]
  · show (squareTorus L).dual.boundary 0 f = 0
    rw [map_zero, Pi.zero_apply]

/-- Property: the syndrome of a product is the sum of the syndromes. -/
theorem syndrome_add (P Q : EdgeChain L × EdgeChain L) :
    syndrome L (P + Q) = syndrome L P + syndrome L Q := by
  funext c
  rcases c with v | f <;> simp [syndrome, map_add]

/-- The syndrome of no error is zero. -/
theorem syndrome_zero : syndrome L 0 = 0 := by
  funext c
  rcases c with v | f <;> simp [syndrome]

/-- Value: an error of one round is recorded in that round and all later ones and in the final
round. -/
theorem syndromeHistory_error (r : Fin T) (P : EdgeChain L × EdgeChain L) :
    syndromeHistory L (Pi.single r P, 0) =
      (fun t => if r ≤ t then syndrome L P else 0, syndrome L P) := by
  refine Prod.ext (funext fun t => ?_) ?_
  · simp only [syndromeHistory, Finset.sum_pi_single', Finset.mem_Iic, Pi.zero_apply, add_zero]
    split_ifs with h
    · rfl
    · exact syndrome_zero L
  · simp [syndromeHistory]

/-- Value: faulty checks show in their own round only and not in the final round. -/
theorem syndromeHistory_fault (f : Fin T → Check L → ZMod 2) :
    syndromeHistory L (0, f) = (f, 0) := by
  refine Prod.ext (funext fun t => ?_) ?_
  · simp [syndromeHistory, syndrome_zero]
  · simp [syndromeHistory, syndrome_zero]

/-- Value: a check that is read wrongly in the round in which an error first violates it is
recorded as satisfied in that round. -/
theorem syndromeHistory_cancel (r : Fin T) (P : EdgeChain L × EdgeChain L) :
    (syndromeHistory L (Pi.single r P, Pi.single r (syndrome L P))).1 r = 0 := by
  show syndrome L (∑ s ∈ Finset.Iic r, (Pi.single r P : Fin T → _) s) +
    (Pi.single r (syndrome L P) : Fin T → _) r = 0
  rw [Finset.sum_pi_single', if_pos (Finset.mem_Iic.2 le_rfl), Pi.single_eq_same,
    ZModModule.add_self]

/-- Property: from one round to the next the record changes by the syndrome of the new error and
the faults of the two rounds: the changes form a chain with the boundary of errors and faults. -/
theorem syndromeHistory_succ (ω : NoiseHistory L T) {t t' : Fin T} (h : (t' : ℕ) = t + 1) :
    (syndromeHistory L ω).1 t + (syndromeHistory L ω).1 t' =
      syndrome L (ω.1 t') + ω.2 t + ω.2 t' := by
  have hI : Finset.Iic t' = insert t' (Finset.Iic t) := by
    ext s
    simp only [Finset.mem_Iic, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
    omega
  have hn : t' ∉ Finset.Iic t := by
    simp only [Finset.mem_Iic, Fin.le_def]
    omega
  show syndrome L (∑ s ∈ Finset.Iic t, ω.1 s) + ω.2 t +
    (syndrome L (∑ s ∈ Finset.Iic t', ω.1 s) + ω.2 t') = _
  rw [hI, Finset.sum_insert hn, syndrome_add]
  rw [add_comm (syndrome L (ω.1 t'))]
  funext c
  simp only [Pi.add_apply]
  grind

/-- Value: the history without errors and faults has probability
`(1 - p) ^ (4 L² T) (1 - q) ^ (2 L² T)`: in each of the `T` rounds two chances on each of `2 L²`
edges and one on each of `2 L²` checks. -/
theorem noiseWeight_empty (p q : ℝ) :
    noiseWeight L p q (0 : NoiseHistory L T) =
      (1 - p) ^ (4 * L ^ 2 * T) * (1 - q) ^ (2 * L ^ 2 * T) := by
  simp only [noiseWeight, bernoulliWeight, Prod.fst_zero, Prod.snd_zero, Pi.zero_apply,
    if_true, Finset.prod_const, Finset.card_univ, Fintype.card_prod, Fintype.card_sum,
    ZMod.card, Fintype.card_fin, ← pow_add, ← pow_mul]
  ring_nf

/-- Property: the probabilities of all histories add up to one. -/
theorem sum_noiseWeight (p q : ℝ) :
    ∑ e : Fin T → EdgeChain L × EdgeChain L, ∑ f : Fin T → Check L → ZMod 2,
      noiseWeight L p q (e, f) = 1 := by
  have h1 : ∑ e : Fin T → EdgeChain L × EdgeChain L,
      ∏ t, bernoulliWeight p (e t).1 * bernoulliWeight p (e t).2 = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (P : EdgeChain L × EdgeChain L) =>
      bernoulliWeight p P.1 * bernoulliWeight p P.2)]
    refine Finset.prod_eq_one fun t _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, sum_bernoulliWeight, mul_one]
  have h2 : ∑ f : Fin T → Check L → ZMod 2, ∏ t, bernoulliWeight q (f t) = 1 := by
    rw [← Fintype.prod_sum (fun (_ : Fin T) (b : Check L → ZMod 2) => bernoulliWeight q b)]
    exact Finset.prod_eq_one fun t _ => sum_bernoulliWeight q
  simp only [noiseWeight, ← Finset.mul_sum, h2, mul_one, h1]

/-! ### Decoders and their failure -/

/-- Example: there is a decoder, answering with some operator that has the final syndrome. -/
theorem exists_isMemoryDecoder : ∃ D : SyndromeRecord L T → PauliError L, IsMemoryDecoder L D := by
  classical
  exact ⟨fun h => if hh : ∃ P, syndrome L P = h.2 then hh.choose else 0, fun ω => by
    have hh : ∃ P, syndrome L P = (syndromeHistory L ω).2 := ⟨_, rfl⟩
    simp only [dif_pos hh]
    exact hh.choose_spec⟩

/-- Property: a decoder matches the final record of every history. -/
theorem syndrome_decoder {D : SyndromeRecord L T → EdgeChain L × EdgeChain L}
    (hD : IsMemoryDecoder L D) (ω : NoiseHistory L T) :
    syndrome L (D (syndromeHistory L ω)) = (syndromeHistory L ω).2 :=
  hD ω

/-- Non-example: answering with no correction is no decoder, for `L ≥ 2`. -/
theorem not_isMemoryDecoder_zero (hL : 2 ≤ L) [NeZero T] :
    ¬IsMemoryDecoder L (fun _ => 0 : SyndromeRecord L T → PauliError L) := by
  intro h
  have h1 := h (Pi.single 0 (0, Pi.single (0, 0, 0) 1), 0)
  rw [Fintype.sum_pi_single', syndrome_zero] at h1
  exact zero_ne_one ((congrFun h1 _).trans (syndrome_single L hL 0 0).1)

/-- Property: a decoder is a rule that guesses a history with the given record and answers with the
product of its errors. -/
theorem isMemoryDecoder_iff_guess [NeZero T] (D : SyndromeRecord L T → PauliError L) :
    IsMemoryDecoder L D ↔ ∀ r ∈ Set.range (syndromeHistory L (T := T)), ∃ ω,
      syndromeHistory L ω = r ∧ D r = ∑ s, ω.1 s := by
  refine ⟨?_, fun h ω => ?_⟩
  · rintro hD _ ⟨ω, rfl⟩
    have h : ∑ s, (Pi.single 0 (D (syndromeHistory L ω)) : Fin T → PauliError L) s =
        D (syndromeHistory L ω) := Fintype.sum_pi_single' _ _
    refine ⟨(Pi.single 0 (D (syndromeHistory L ω)),
      fun t => (syndromeHistory L ω).1 t + syndrome L (D (syndromeHistory L ω))),
      Prod.ext (funext fun t => ?_) ((congrArg _ h).trans (hD ω)), h.symm⟩
    have ht : ∑ s ∈ Finset.Iic t, (Pi.single 0 (D (syndromeHistory L ω)) : Fin T → PauliError L) s =
        D (syndromeHistory L ω) := by
      rw [Finset.sum_pi_single', if_pos (Finset.mem_Iic.2 (Fin.zero_le t))]
    change syndrome L (∑ s ∈ Finset.Iic t, _) + _ = _
    rw [ht, add_left_comm, ZModModule.add_self, add_zero]
  · obtain ⟨ω', h, hD⟩ := h _ ⟨ω, rfl⟩
    exact (congrArg (syndrome L) hD).trans (congrArg Prod.snd h)

/-- **The source's decoder.** Answering every record with the product of the errors of a most
probable history with that record, a chain of least weight in space-time, is a decoder. -/
theorem isMemoryDecoder_of_mostProbable (p q : ℝ) {D : SyndromeRecord L T → PauliError L}
    (hD : ∀ r ∈ Set.range (syndromeHistory L), ∃ ω, syndromeHistory L ω = r ∧ D r = ∑ s, ω.1 s ∧
      ∀ ω', syndromeHistory L ω' = r → noiseWeight L p q ω' ≤ noiseWeight L p q ω) :
    IsMemoryDecoder L D := fun ω => by
  obtain ⟨ω', h, hD, -⟩ := hD _ ⟨ω, rfl⟩
  exact (congrArg (syndrome L) hD).trans (congrArg Prod.snd h)

/-- **The source's decoder** exists: there is a decoder that answers every record with the product
of the errors of a most probable history with that record. -/
theorem exists_mostProbable (p q : ℝ) : ∃ D : SyndromeRecord L T → PauliError L,
    IsMemoryDecoder L D ∧ ∀ r ∈ Set.range (syndromeHistory L), ∃ ω, syndromeHistory L ω = r ∧
      D r = ∑ s, ω.1 s ∧
        ∀ ω', syndromeHistory L ω' = r → noiseWeight L p q ω' ≤ noiseWeight L p q ω := by
  classical
  have h (r : SyndromeRecord L T) : ∃ P : PauliError L, r ∈ Set.range (syndromeHistory L) →
      ∃ ω, syndromeHistory L ω = r ∧ P = ∑ s, ω.1 s ∧
        ∀ ω', syndromeHistory L ω' = r → noiseWeight L p q ω' ≤ noiseWeight L p q ω := by
    by_cases hr : r ∈ Set.range (syndromeHistory L)
    · obtain ⟨ω, hω, h⟩ := (Set.toFinite {ω | syndromeHistory L ω = r}).exists_maximalFor
        (noiseWeight L p q) _ hr
      exact ⟨_, fun _ => ⟨ω, hω, rfl, fun ω' h' => not_lt.1 fun hlt => hlt.not_ge (h h' hlt.le)⟩⟩
    · exact ⟨0, fun h => absurd h hr⟩
  choose D hD using h
  exact ⟨D, isMemoryDecoder_of_mostProbable L p q hD, hD⟩

/-- Property: faults alone call for no correction, so a decoder does not trust the last noisy
round. -/
theorem syndrome_decoder_fault {D : SyndromeRecord L T → PauliError L} (hD : IsMemoryDecoder L D)
    (f : Fin T → Check L → ZMod 2) : syndrome L (D (syndromeHistory L (0, f))) = 0 := by
  rw [hD]
  simp [syndrome_zero]

/-- Without noise only the empty history has positive probability. -/
theorem noiseWeight_zero {ω : NoiseHistory L T} (h : ω ≠ 0) : noiseWeight L 0 0 ω = 0 := by
  classical
  rw [noiseWeight]
  by_cases he : ω.1 = 0
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 (fun hf : ω.2 = 0 => h (Prod.ext he hf))
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ t)
      (by rw [bernoulliWeight_zero, if_neg]; exact ht))
  · obtain ⟨t, ht⟩ := Function.ne_iff.1 he
    refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ t) ?_) _
    by_cases hx : (ω.1 t).1 = 0
    · refine mul_eq_zero_of_right _ ?_
      rw [bernoulliWeight_zero, if_neg]
      exact fun hz => ht (Prod.ext hx hz)
    · exact mul_eq_zero_of_left (by rw [bernoulliWeight_zero, if_neg hx]) _

open scoped Classical in
/-- Value: without noise the failure probability is `1` or `0` according as the answer to the
empty record leaves the code space or is a logical error, or neither. -/
theorem memoryFailureProbability_zero (D : SyndromeRecord L T → EdgeChain L × EdgeChain L) :
    memoryFailureProbability L 0 0 D =
      if syndrome L (D 0) ≠ 0 ∨ IsLogicalError L (D 0) then 1 else 0 := by
  have hrec : syndromeHistory L ((0 : Fin T → EdgeChain L × EdgeChain L), 0) = 0 :=
    syndromeHistory_fault L 0
  rw [memoryFailureProbability, Finset.sum_eq_single (0 : Fin T → EdgeChain L × EdgeChain L)]
  · rw [Finset.sum_filter, Finset.sum_eq_single (0 : Fin T → Check L → ZMod 2)]
    · simp only [Pi.zero_apply, Finset.sum_const_zero, zero_add, hrec]
      split_ifs
      · exact (noiseWeight_empty L 0 0).trans (by simp)
      · rfl
    · intro f _ hf
      rw [noiseWeight_zero L (fun h => hf (congrArg Prod.snd h))]
      simp
    · exact fun h => absurd (Finset.mem_univ _) h
  · intro e _ he
    exact Finset.sum_eq_zero fun f _ => noiseWeight_zero L fun h => he (congrArg Prod.fst h)
  · exact fun h => absurd (Finset.mem_univ _) h

/-- Property: the failure probability lies in `[0, 1]` when `p` does. -/
theorem memoryFailureProbability_mem {p q : ℝ} (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hq₀ : 0 ≤ q)
    (hq₁ : q ≤ 1)
    (D : SyndromeRecord L T → EdgeChain L × EdgeChain L) :
    memoryFailureProbability L p q D ∈ Set.Icc 0 1 := by
  have hw : ∀ ω : NoiseHistory L T, 0 ≤ noiseWeight L p q ω := fun ω =>
    mul_nonneg (Finset.prod_nonneg fun t _ =>
        mul_nonneg (bernoulliWeight_nonneg h₀ h₁ _) (bernoulliWeight_nonneg h₀ h₁ _))
      (Finset.prod_nonneg fun t _ => bernoulliWeight_nonneg hq₀ hq₁ _)
  refine ⟨Finset.sum_nonneg fun e _ => Finset.sum_nonneg fun f _ => hw _, ?_⟩
  refine le_trans (Finset.sum_le_sum fun e _ => ?_) (sum_noiseWeight L p q).le
  exact Finset.sum_le_univ_sum_of_nonneg fun f => hw _

/-- Stabilizer elements have no syndrome. -/
theorem syndrome_of_mem_trivialPairs {Q : EdgeChain L × EdgeChain L} (hQ : Q ∈ trivialPairs L) :
    syndrome L Q = 0 := by
  funext c
  rcases c with v | f
  · show (squareTorus L).boundary Q.2 v = 0
    rw [boundary_apply, dotProduct_comm]
    exact dotProduct_eq_zero L hQ.2
      (by rw [dual_boundaries_squareTorus]; exact Submodule.subset_span ⟨v, rfl⟩)
  · show (squareTorus L).dual.boundary Q.1 f = 0
    rw [dual_boundary_apply]
    exact dotProduct_eq_zero L
      (by rw [boundaries_squareTorus]; exact Submodule.subset_span ⟨f, rfl⟩) hQ.1

open scoped Classical in
/-- **The optimal decoder.** If errors and faults are neither impossible nor certain, then answering
every record with an operator that succeeds with the greatest probability is a decoder. -/
theorem isMemoryDecoder_of_maximumLikelihood {p q : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (hq : q ∈ Set.Ioo (0 : ℝ) 1) {D : SyndromeRecord L T → PauliError L}
    (hD : ∀ r ∈ Set.range (syndromeHistory L (T := T)), ∀ P,
      ∑ e : Fin T → PauliError L with ∑ s, e s + P ∈ trivialPairs L,
          ∑ f with syndromeHistory L (e, f) = r, noiseWeight L p q (e, f) ≤
        ∑ e : Fin T → PauliError L with ∑ s, e s + D r ∈ trivialPairs L,
          ∑ f with syndromeHistory L (e, f) = r, noiseWeight L p q (e, f)) :
    IsMemoryDecoder L D := by
  have hb {ι : Type} [Fintype ι] {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (b : ι → ZMod 2) :
      0 < bernoulliWeight x b :=
    Finset.prod_pos fun i _ => by split_ifs <;> linarith [hx.1, hx.2]
  have hw (ω : NoiseHistory L T) : 0 < noiseWeight L p q ω :=
    mul_pos (Finset.prod_pos fun t _ => mul_pos (hb hp _) (hb hp _))
      (Finset.prod_pos fun t _ => hb hq _)
  rintro ⟨e, f⟩
  have h : 0 < ∑ e' : Fin T → PauliError L with ∑ s, e' s + ∑ s, e s ∈ trivialPairs L,
      ∑ f' with syndromeHistory L (e', f') = syndromeHistory L (e, f), noiseWeight L p q (e', f') :=
    Finset.sum_pos' (fun e' _ => Finset.sum_nonneg fun f' _ => (hw _).le)
      ⟨e, by simp [ZModModule.add_self], Finset.sum_pos (fun f' _ => hw _) ⟨f, by simp⟩⟩
  obtain ⟨e', he, h'⟩ :=
    Finset.exists_ne_zero_of_sum_ne_zero (h.trans_le (hD _ ⟨(e, f), rfl⟩ _)).ne'
  obtain ⟨f', hf, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero h'
  have h1 := syndrome_of_mem_trivialPairs L (Finset.mem_filter.1 he).2
  rw [syndrome_add, add_eq_zero_iff_eq_neg, ZModModule.neg_eq_self] at h1
  exact h1.symm.trans (congrArg Prod.snd (Finset.mem_filter.1 hf).2)

/-- Property: changing every correction by stabilizer elements keeps the failure probability. -/
theorem memoryFailureProbability_add (p q : ℝ) (D : SyndromeRecord L T → EdgeChain L × EdgeChain L)
    (Q : SyndromeRecord L T → EdgeChain L × EdgeChain L) (hQ : ∀ h, Q h ∈ trivialPairs L) :
    memoryFailureProbability L p q (D + Q) = memoryFailureProbability L p q D := by
  classical
  rw [memoryFailureProbability, memoryFailureProbability]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ fun _ _ => rfl
  refine Finset.filter_congr fun f _ => ?_
  rw [Pi.add_apply, ← add_assoc, syndrome_add L _ (Q _), syndrome_of_mem_trivialPairs L (hQ _),
    add_zero, isLogicalError_add_iff L (hQ _)]

/-- Value: a decoder that answers the empty record with a row of phase flips always fails without
noise. -/
theorem memoryFailureProbability_rowLoop :
    memoryFailureProbability L 0 0 (fun _ : SyndromeRecord L T => (0, rowLoop 0)) = 1 := by
  rw [memoryFailureProbability_zero, if_pos (Or.inr (isLogicalError_rowLoop L 0))]

/-- Value: for `L ≥ 2` answering the empty record with one phase flip always fails without noise:
the answer is no logical error, but it does not return the state to the code space. -/
theorem memoryFailureProbability_single (hL : 2 ≤ L) :
    ¬IsLogicalError L (0, Pi.single (0, 0, 0) 1) ∧
      memoryFailureProbability L 0 0
        (fun _ : SyndromeRecord L T => (0, Pi.single (0, 0, 0) 1)) = 1 := by
  refine ⟨not_isLogicalError_single L hL, ?_⟩
  rw [memoryFailureProbability_zero, if_pos (Or.inl fun h =>
    one_ne_zero ((syndrome_single L hL 0 0).1.symm.trans (congrFun h _)))]

open scoped Classical in
/-- Property: for a decoder failure is the event that the error times the correction is a logical
error, as every correction returns to the code space. -/
theorem memoryFailureProbability_of_isMemoryDecoder (p q : ℝ)
    {D : SyndromeRecord L T → PauliError L} (hD : IsMemoryDecoder L D) :
    memoryFailureProbability L p q D = ∑ e : Fin T → EdgeChain L × EdgeChain L,
      ∑ f : Fin T → Check L → ZMod 2
        with IsLogicalError L ((∑ s, e s) + D (syndromeHistory L (e, f))),
        noiseWeight L p q (e, f) := by
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr ?_ fun _ _ => rfl
  refine Finset.filter_congr fun f _ => or_iff_right fun h => h ?_
  rw [syndrome_add, hD (e, f), ZModModule.add_self]

open scoped Classical in
/-- Property: for a decoder failing and succeeding have total probability one, a success being a
history whose accumulated error and correction differ by stabilizer elements. -/
theorem memoryFailureProbability_add_success (p q : ℝ)
    {D : SyndromeRecord L T → EdgeChain L × EdgeChain L} (hD : IsMemoryDecoder L D) :
    memoryFailureProbability L p q D + ∑ e : Fin T → EdgeChain L × EdgeChain L,
      ∑ f : Fin T → Check L → ZMod 2 with D (syndromeHistory L (e, f)) - ∑ s, e s ∈ trivialPairs L,
        noiseWeight L p q (e, f) = 1 := by
  have hiff : ∀ ω : NoiseHistory L T,
      IsLogicalError L ((∑ s, ω.1 s) + D (syndromeHistory L ω)) ↔
        ¬D (syndromeHistory L ω) - ∑ s, ω.1 s ∈ trivialPairs L := fun ω => by
    have h0 : syndrome L ((∑ s, ω.1 s) + D (syndromeHistory L ω)) = 0 := by
      rw [syndrome_add, hD ω, ZModModule.add_self]
    rw [ZModModule.sub_eq_add, add_comm (D _), isLogicalError_iff]
    exact ⟨fun h => h.2.2, fun h =>
      ⟨funext fun v => congrFun h0 (Sum.inr v), funext fun v => congrFun h0 (Sum.inl v), h⟩⟩
  rw [memoryFailureProbability_of_isMemoryDecoder L p q hD, ← Finset.sum_add_distrib]
  refine Eq.trans (Finset.sum_congr rfl fun e _ => ?_) (sum_noiseWeight L p q)
  rw [Finset.filter_congr fun f _ => hiff (e, f)]
  exact Finset.sum_filter_not_add_sum_filter _ _ _

/-- Value: at `p = 1/2`, whatever `q` and `T ≥ 1` are, every decoder fails with probability at least `1/2`, since phase flips
along a row in the first round change no record and turn every success into a failure. -/
theorem memoryFailureProbability_half_le [NeZero T] {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    {D : SyndromeRecord L T → EdgeChain L × EdgeChain L} (hD : IsMemoryDecoder L D) :
    1 / 2 ≤ memoryFailureProbability L (1 / 2) q D := by
  classical
  have hb : ∀ {ι : Type} [Fintype ι] (b : ι → ZMod 2),
      bernoulliWeight (1 / 2 : ℝ) b = (1 / 2) ^ Fintype.card ι := fun b =>
    (Finset.prod_congr rfl fun i _ => by split_ifs <;> norm_num).trans (Finset.prod_const _)
  have hconst : ∀ (e e' : Fin T → EdgeChain L × EdgeChain L) (f : Fin T → Check L → ZMod 2),
      noiseWeight L (1 / 2) q (e, f) = noiseWeight L (1 / 2) q (e', f) := fun e e' f => by
    simp only [noiseWeight, hb]
  have hnn : ∀ ω : NoiseHistory L T, 0 ≤ noiseWeight L (1 / 2) q ω := fun ω => by
    simp only [noiseWeight, hb]
    exact mul_nonneg (by positivity)
      (Finset.prod_nonneg fun t _ => bernoulliWeight_nonneg hq₀ hq₁ _)
  set Q : EdgeChain L × EdgeChain L := (0, rowLoop 0) with hQ
  have hQ' := (isLogicalError_iff L Q).1 (isLogicalError_rowLoop L 0)
  have hsQ : syndrome L Q = 0 := funext fun c => by
    rcases c with v | v <;> simp [syndrome, hQ'.1, hQ'.2.1]
  set φ : (Fin T → EdgeChain L × EdgeChain L) ≃ (Fin T → EdgeChain L × EdgeChain L) :=
    Equiv.addRight (Pi.single 0 Q) with hφ
  have hsum : ∀ e, (∑ s, φ e s) = (∑ s, e s) + Q := fun e => by
    simp [hφ, Finset.sum_add_distrib]
  have hrec : ∀ e f, syndromeHistory L (φ e, f) = syndromeHistory L (e, f) := fun e f => by
    refine Prod.ext (funext fun t => ?_) ?_
    · simp only [syndromeHistory, hφ, Equiv.coe_addRight, Pi.add_apply, Finset.sum_add_distrib,
        syndrome_add, Finset.sum_pi_single', Finset.mem_Iic]
      rw [if_pos (show (0 : Fin T) ≤ t by simp), hsQ, add_zero]
    · show syndrome L (∑ s, φ e s) = syndrome L (∑ s, e s)
      rw [hsum, syndrome_add, hsQ, add_zero]
  have hflip : ∀ e f, D (syndromeHistory L (e, f)) - ∑ s, e s ∈ trivialPairs L →
      IsLogicalError L ((∑ s, φ e s) + D (syndromeHistory L (φ e, f))) := fun e f h => by
    rw [hrec, hsum, show (∑ s, e s) + Q + D (syndromeHistory L (e, f)) =
      Q + (D (syndromeHistory L (e, f)) - ∑ s, e s) by rw [ZModModule.sub_eq_add]; abel,
      isLogicalError_add_iff L h]
    exact isLogicalError_rowLoop L 0
  have htot := memoryFailureProbability_add_success L (1 / 2) q hD
  suffices hle : ∑ e : Fin T → EdgeChain L × EdgeChain L, ∑ f : Fin T → Check L → ZMod 2
      with D (syndromeHistory L (e, f)) - ∑ s, e s ∈ trivialPairs L, noiseWeight L (1 / 2) q (e, f) ≤
        memoryFailureProbability L (1 / 2) q D by
    linarith
  rw [memoryFailureProbability_of_isMemoryDecoder L _ _ hD,
    ← φ.sum_comp fun e => ∑ f : Fin T → Check L → ZMod 2
    with IsLogicalError L ((∑ s, e s) + D (syndromeHistory L (e, f))), noiseWeight L (1 / 2) q (e, f)]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [Finset.sum_congr rfl fun f _ => hconst e (φ e) f]
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (fun f hf => Finset.mem_filter.2 ⟨Finset.mem_univ f, hflip e f (Finset.mem_filter.1 hf).2⟩)
    fun f _ _ => hnn _

open scoped Classical in
/-- Value: with no round at all nothing goes wrong before the perfect reading, so for all `p` and
`q` the failure probability is `1` or `0` according to the answer to the only record. -/
theorem memoryFailureProbability_no_round (p q : ℝ)
    (D : SyndromeRecord L 0 → PauliError L) :
    memoryFailureProbability L p q D =
      if syndrome L (D 0) ≠ 0 ∨ IsLogicalError L (D 0) then 1 else 0 := by
  have h : ∀ ω : NoiseHistory L 0, syndromeHistory L ω = 0 := fun ω =>
    Prod.ext (funext fun t => t.elim0) (by simp [syndromeHistory, syndrome_zero])
  simp only [memoryFailureProbability, Finset.sum_filter, h, noiseWeight, Finset.univ_eq_empty,
    Finset.sum_empty, Finset.prod_empty, zero_add, mul_one, Fintype.sum_unique]

/-- On the torus with one face only zero bounds and cobounds, and every chain is a cycle and a
cocycle. -/
theorem isLogicalError_one (P : EdgeChain 1 × EdgeChain 1) : IsLogicalError 1 P ↔ P ≠ 0 := by
  have hs : ∀ s, starVec 1 s = 0 := by decide
  have hf : ∀ f, faceVec 1 f = 0 := by decide
  have h1 : (squareTorus 1).boundaries = ⊥ := by
    rw [boundaries_squareTorus, Submodule.span_eq_bot]
    rintro _ ⟨f, rfl⟩
    exact hf f
  have h2 : (squareTorus 1).dual.boundaries = ⊥ := by
    rw [dual_boundaries_squareTorus, Submodule.span_eq_bot]
    rintro _ ⟨s, rfl⟩
    exact hs s
  have h3 : ∀ x, (squareTorus 1).dual.boundary x = 0 := fun x => funext fun f => by
    rw [dual_boundary_apply, hf, zero_dotProduct, Pi.zero_apply]
  have h4 : ∀ z, (squareTorus 1).boundary z = 0 := fun z => funext fun s => by
    rw [boundary_apply, hs, zero_dotProduct, Pi.zero_apply]
  rw [isLogicalError_iff]
  simp [h1, h2, h3, h4, Prod.ext_iff]

/-- Value: on the torus with one face, in one round, the answer zero is a decoder, and it fails
unless all four possible errors are absent, with probability `1 - (1 - p) ^ 4` whatever the
probability `q` of a faulty check. -/
theorem memoryFailureProbability_one (p q : ℝ) :
    IsMemoryDecoder 1 (fun _ => 0 : SyndromeRecord 1 1 → PauliError 1) ∧
      memoryFailureProbability 1 p q (fun _ : SyndromeRecord 1 1 => 0) = 1 - (1 - p) ^ 4 := by
  classical
  have hs : ∀ P : EdgeChain 1 × EdgeChain 1, syndrome 1 P = 0 := fun P => by
    by_cases hP : P = 0
    · rw [hP, syndrome_zero]
    · obtain ⟨h1, h2, -⟩ := (isLogicalError_iff 1 P).1 ((isLogicalError_one P).2 hP)
      funext c
      rcases c with v | v <;> simp [syndrome, h1, h2]
  refine ⟨fun ω => by rw [hs, hs], ?_⟩
  have h0 : ∑ f : Fin 1 → Check 1 → ZMod 2, noiseWeight 1 p q (0, f) = (1 - p) ^ 4 := by
    simp only [noiseWeight, Fin.prod_univ_one, Pi.zero_apply, Prod.fst_zero, Prod.snd_zero,
      ← Finset.mul_sum]
    rw [show ∑ f : Fin 1 → Check 1 → ZMod 2, bernoulliWeight q (f 0) = 1 from
      (Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Check 1 → ZMod 2)) _ _ fun f => rfl).trans
        (sum_bernoulliWeight q), mul_one]
    simp [bernoulliWeight, ← pow_add]
  have hite : ∀ e : Fin 1 → EdgeChain 1 × EdgeChain 1,
      ∑ f : Fin 1 → Check 1 → ZMod 2
          with IsLogicalError 1 ((∑ s, e s) + (fun _ => 0) (syndromeHistory 1 (e, f))),
        noiseWeight 1 p q (e, f) = (∑ f, noiseWeight 1 p q (e, f)) -
          if e = 0 then (1 - p) ^ 4 else 0 := fun e => by
    rw [Finset.sum_filter]
    by_cases he : e = 0
    · subst he
      simp [isLogicalError_one, h0]
    · have h0' : e 0 ≠ 0 := fun h => he (funext fun t => by rwa [Subsingleton.elim t 0])
      simp [isLogicalError_one, he, h0']
  rw [memoryFailureProbability_of_isMemoryDecoder 1 p q (fun ω => by rw [hs, hs]),
    Finset.sum_congr rfl fun e _ => hite e,
    Finset.sum_sub_distrib, sum_noiseWeight]
  simp

/-- Value: on the torus with one face, one round in which one of the two checks is read wrongly and
nothing else goes wrong has probability `(1 - p) ^ 4 q (1 - q)`. -/
theorem noiseWeight_fault (p q : ℝ) :
    noiseWeight 1 p q ((0, fun _ => Sum.elim 1 0) : NoiseHistory 1 1) =
      (1 - p) ^ 4 * (q * (1 - q)) := by
  simp only [noiseWeight, bernoulliWeight, Fin.prod_univ_one, Pi.zero_apply, Prod.fst_zero,
    Prod.snd_zero, Fintype.prod_sum_type]
  simp [← pow_add]

/-- Value: there are `4 ^ (2 L²)` Pauli operators up to phase. -/
theorem card_pauliError : Nat.card (PauliError L) = 4 ^ (2 * L ^ 2) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_add]
  rw [show (4 : ℕ) = 2 ^ 2 from rfl, ← pow_mul]
  ring_nf

/-- Property: pairs of chains name the Pauli operators up to phase without repetition: two operators
that agree up to a phase `i ^ a` have one pair. -/
theorem pauliError_injective (P Q : PauliError L) (a : ℕ)
    (h : pauliOp a P.1 P.2 = pauliOp 0 Q.1 Q.2) : P = Q :=
  Prod.ext ((pauliOp_eq_iff _ _ _ _ _ _).1 h).2.1 ((pauliOp_eq_iff _ _ _ _ _ _).1 h).2.2

/-- Link: pairs of chains are the elements of the Pauli group modulo the four phases. The
homomorphism sends `i ^ a` times the product of `σˣ` over `x` and `σᶻ` over `z` to `(x, z)`. -/
theorem exists_hom_pauliError :
    ∃ f : pauliGroup (ZMod L × ZMod L × Fin 2) →* Multiplicative (PauliError L),
      Function.Surjective f ∧ ∀ P e, f P = Multiplicative.ofAdd e ↔ ∃ a : ℕ,
        (P.1 : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2)) =
          Complex.I ^ a • (pauliXString e.1 * pauliZString e.2) :=
  Checks.PauliErrors.exists_hom_pauliError L

open Checks.NoiseChannel in
/-- Property: each round sends every qubit through the channel
`ρ ↦ (1 - p)² ρ + p (1 - p) X ρ X + p (1 - p) Z ρ Z + p² Y ρ Y`. The states `E ρ E*` after the
accumulated errors `E`, with the probabilities of the histories that have the faulty checks `f`, add
up to the image of `ρ` under `T` rounds of the channels, times the probability of `f`. -/
theorem sum_noiseWeight_smul (p q : ℝ) (f : Fin T → Check L → ZMod 2)
    {l : List (ZMod L × ZMod L × Fin 2)} (hl : l.Nodup) (hm : ∀ i, i ∈ l)
    (ρ : QubitSpace (ZMod L × ZMod L × Fin 2) →L[ℂ] QubitSpace (ZMod L × ZMod L × Fin 2)) :
    (∀ (i : ZMod L × ZMod L × Fin 2) σ, qubitChannel p i σ = ((1 - p) ^ 2 : ℂ) • σ +
        (p * (1 - p) : ℂ) • (pauliX i * σ * pauliX i) +
        (p * (1 - p) : ℂ) • (pauliZ i * σ * pauliZ i) +
        (p ^ 2 : ℂ) • (pauliY i * σ * pauliY i)) ∧
      ∑ e : Fin T → PauliError L, (noiseWeight L p q (e, f) : ℂ) •
          (pauliXString (∑ t, e t).1 * pauliZString (∑ t, e t).2 * ρ *
            star (pauliXString (∑ t, e t).1 * pauliZString (∑ t, e t).2)) =
        ((∏ t, bernoulliWeight q (f t) : ℝ) : ℂ) • ((l.map (qubitChannel p)).prod ^ T) ρ :=
  ⟨fun _ _ => rfl, Checks.NoiseChannel.sum_noiseWeight_smul p q f hl hm ρ⟩

/-- Value: a record has one bit for each of the `2 L²` checks in each of `T + 1` rounds. -/
theorem card_syndromeRecord :
    Nat.card (SyndromeRecord L T) = 2 ^ (2 * L ^ 2 * (T + 1)) := by
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, ZMod.card, Fintype.card_fin,
    ← pow_mul, ← pow_add]
  ring_nf

end NoisyMemorySanity

end ToricCode
