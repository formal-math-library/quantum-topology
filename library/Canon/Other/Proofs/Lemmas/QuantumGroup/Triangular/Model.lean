import Canon.Other.Proofs.QuantumGroup.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.SerreCommutator
import Mathlib.Algebra.RingQuot
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# A representation of the quantum group on a model of its triangular decomposition

`U⁺`, presented by the quantum Serre relations, is the coefficient module; the basis is a word in
the `F i` and a weight of the lattice. The operators satisfy all relations of the quantum group
except the Serre relations of the `F i`, which hold on the quotient by the span of the vectors
`F_w (S z)`, `S` a Serre element. This span is stable because the Serre elements commute with every
`E l`.
-/

noncomputable section

open Finsupp

namespace Canon.RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {X : Type*} [AddCommGroup X] (R : RootDatum D X)
  {k : Type*} [Field k] (q : kˣ)

variable (D) in
/-- The quantum Serre relations among free generators. -/
def posRel (q : kˣ) (a b : FreeAlgebra k I) : Prop :=
  ∃ i j, i ≠ j ∧ a = D.quantumSerre q (FreeAlgebra.ι k) i j ∧ b = 0

variable (D) in
/-- The algebra on generators subject to the quantum Serre relations only. -/
def Pos (q : kˣ) : Type _ := RingQuot (posRel D q)

instance (q : kˣ) : Ring (Pos D q) := inferInstanceAs (Ring (RingQuot (posRel D q)))

instance (q : kˣ) : Algebra k (Pos D q) := inferInstanceAs (Algebra k (RingQuot (posRel D q)))

variable (D) in
/-- The quotient map onto `Pos`. -/
def posMk (q : kˣ) : FreeAlgebra k I →ₐ[k] Pos D q := RingQuot.mkAlgHom k (posRel D q)

variable (D) in
/-- A generator of `Pos`. -/
def theta (q : kˣ) (i : I) : Pos D q :=
  posMk D q (FreeAlgebra.ι k i)

lemma quantumSerre_theta {i j : I} (h : i ≠ j) : D.quantumSerre q (theta D q) i j = 0 := by
  have : posMk D q (D.quantumSerre q (FreeAlgebra.ι k) i j) = posMk D q 0 :=
    RingQuot.mkAlgHom_rel k (s := posRel D q) ⟨i, j, h, rfl, rfl⟩
  rwa [D.map_quantumSerre, map_zero] at this

/-- The module of the model: finite sums over words in the `F i` and lattice elements, with
coefficients in `Pos`. -/
abbrev Carrier (_R : RootDatum D X) (q : kˣ) : Type _ := (List I × X) →₀ Pos D q

/-- Minus the exponent by which `K μ` rescales the word `w`. -/
def wordExp (μ : X) (w : List I) : ℤ := (w.map fun j => (D.d j : ℤ) * R.coroot j μ).sum

/-- The operator of `F i`. -/
def opF (i : I) : Carrier R q →ₗ[k] Carrier R q :=
  lsum k fun t => lsingle (i :: t.1, t.2)

/-- The operator of `K μ`. -/
def opK (μ : X) : Carrier R q →ₗ[k] Carrier R q :=
  lsum k fun t => ((q ^ (-wordExp R μ t.1) : kˣ) : k) • lsingle (t.1, μ + t.2)

/-- The scalar `(qᵢ - qᵢ⁻¹)⁻¹`. -/
def coeff (_R : RootDatum D X) (q : kˣ) (i : I) : k :=
  (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹

open scoped Classical in
/-- The operator of `E i` on the vectors with a given word and weight. -/
def eBase (i : I) : List I → X → (Pos D q →ₗ[k] Carrier R q)
  | [], γ => ((q ^ (-((D.d i : ℤ) * R.coroot i γ)) : kˣ) : k) •
      (lsingle ([], γ) ∘ₗ LinearMap.mulLeft k (theta D q i))
  | j :: w, γ => opF R q j ∘ₗ eBase i w γ +
      if i = j then coeff R q i • ((opK R q (R.root i) - opK R q (-R.root i)) ∘ₗ lsingle (w, γ))
      else 0

/-- The operator of `E i`. -/
def opE (i : I) : Carrier R q →ₗ[k] Carrier R q := lsum k fun t => eBase R q i t.1 t.2

variable {R q}

@[simp] lemma opF_single (i : I) (w : List I) (γ : X) (y : Pos D q) :
    opF R q i (single (w, γ) y) = single (i :: w, γ) y := by simp [opF]

@[simp] lemma opK_single (μ : X) (w : List I) (γ : X) (y : Pos D q) :
    opK R q μ (single (w, γ) y) =
      ((q ^ (-wordExp R μ w) : kˣ) : k) • single (w, μ + γ) y := by
  simp [opK]

@[simp] lemma opE_nil (i : I) (γ : X) (y : Pos D q) :
    opE R q i (single ([], γ) y) =
      ((q ^ (-((D.d i : ℤ) * R.coroot i γ)) : kˣ) : k) • single ([], γ) (theta D q i * y) := by
  simp [opE, eBase]

lemma opE_opF (i j : I) [Decidable (i = j)] (z : Carrier R q) :
    opE R q i (opF R q j z) = opF R q j (opE R q i z) +
      if i = j then coeff R q i • (opK R q (R.root i) z - opK R q (-R.root i) z) else 0 := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> module
  | single t y =>
    obtain ⟨w, γ⟩ := t
    rw [opF_single]
    simp only [opE, lsum_single, eBase]
    split_ifs <;> simp

lemma opK_zero (z : Carrier R q) : opK R q 0 z = z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t y => obtain ⟨w, γ⟩ := t; simp [wordExp]

lemma wordExp_add (μ ν : X) : ∀ w : List I, wordExp R (μ + ν) w = wordExp R μ w + wordExp R ν w
  | [] => by simp [wordExp]
  | j :: w => by
    have ih := wordExp_add μ ν w
    simp only [wordExp, List.map_cons, List.sum_cons, map_add, mul_add] at ih ⊢
    rw [ih]; ring

lemma opK_opK (μ ν : X) (z : Carrier R q) :
    opK R q μ (opK R q ν z) = opK R q (μ + ν) z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    rw [opK_single, map_smul, opK_single, opK_single, smul_smul, wordExp_add, ← add_assoc,
      ← Units.val_mul, ← zpow_add]
    congr 3
    ring

lemma opK_opF (μ : X) (j : I) (z : Carrier R q) :
    opK R q μ (opF R q j z) =
      ((q ^ (-((D.d j : ℤ) * R.coroot j μ)) : kˣ) : k) • opF R q j (opK R q μ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    rw [opF_single, opK_single, opK_single, map_smul, opF_single, smul_smul, ← Units.val_mul,
      ← zpow_add]
    congr 3
    simp [wordExp, List.map_cons, add_comm]

lemma opK_opE (μ : X) (i : I) (z : Carrier R q) :
    opK R q μ (opE R q i z) =
      ((q ^ ((D.d i : ℤ) * R.coroot i μ) : kˣ) : k) • opE R q i (opK R q μ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    induction w with
    | nil =>
      rw [opE_nil, map_smul, opK_single, opK_single, map_smul, opE_nil, smul_smul, smul_smul,
        smul_smul, ← Units.val_mul, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add,
        ← zpow_add]
      congr 3
      simp [wordExp, map_add]
      ring
    | cons j w ih =>
      classical
      rw [← opF_single, opE_opF, map_add, opK_opF, ih, map_smul, opK_opF, map_smul, opE_opF,
        smul_add, smul_add]
      congr 1
      · rw [smul_smul, smul_smul, mul_comm]
      · split_ifs with h
        · subst h
          rw [map_smul, map_sub, opK_opK, opK_opK, opK_opK, opK_opK, add_comm μ, add_comm μ,
            smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
            one_smul]
        · simp

/-! ### The Serre vectors and the quotient -/

variable (R q)

/-- The operator of a word in the `F i`. -/
def opFWord (w : List I) : Carrier R q →ₗ[k] Carrier R q :=
  (w.map (opF R q)).prod

/-- The span of all `F_w (S z)`, with `S` a quantum Serre element in the `F i`. -/
def serreSpan : Submodule k (Carrier R q) :=
  Submodule.span k {x | ∃ (w : List I) (i j : I) (z : Carrier R q),
    i ≠ j ∧ x = opFWord R q w (D.quantumSerre q (opF R q) i j z)}

variable {R q}

@[simp] lemma opFWord_nil (z : Carrier R q) : opFWord R q [] z = z := rfl

@[simp] lemma opFWord_cons (l : I) (w : List I) (z : Carrier R q) :
    opFWord R q (l :: w) z = opF R q l (opFWord R q w z) := by
  simp [opFWord, Module.End.mul_apply]

lemma serre_mem {w : List I} {i j : I} (h : i ≠ j) (z : Carrier R q) :
    opFWord R q w (D.quantumSerre q (opF R q) i j z) ∈ serreSpan R q :=
  Submodule.subset_span ⟨w, i, j, z, h, rfl⟩

lemma serreSpan_le_comap {T : Carrier R q →ₗ[k] Carrier R q}
    (h : ∀ (w : List I) (i j : I) (z : Carrier R q), i ≠ j →
      T (opFWord R q w (D.quantumSerre q (opF R q) i j z)) ∈ serreSpan R q) :
    serreSpan R q ≤ (serreSpan R q).comap T := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w, i, j, z, hij, rfl⟩
  exact h w i j z hij

lemma opF_preserves (l : I) : serreSpan R q ≤ (serreSpan R q).comap (opF R q l) :=
  serreSpan_le_comap fun w i j z h => by
    rw [← opFWord_cons]; exact serre_mem h z

lemma opK_preserves (μ : X) : serreSpan R q ≤ (serreSpan R q).comap (opK R q μ) :=
  serreSpan_le_comap fun w i j z h => by
    induction w with
    | nil =>
      have hcomm := R.commute_qCommIter q (f := opF R q) (κ := opK R q)
        (fun γ l => LinearMap.ext fun x => opK_opF γ l x) μ i j (1 - D.a i j).toNat
      rw [← D.quantumSerre_eq_qCommIter q (opF R q) h] at hcomm
      rw [opFWord_nil, ← Module.End.mul_apply, hcomm]
      exact Submodule.smul_mem _ _ (serre_mem (w := []) h _)
    | cons l w ih =>
      rw [opFWord_cons, opK_opF]
      exact Submodule.smul_mem _ _ (opF_preserves l ih)

lemma opE_serre {i j : I} (h : i ≠ j) (l : I) :
    opE R q l * D.quantumSerre q (opF R q) i j =
      D.quantumSerre q (opF R q) i j * opE R q l := by
  classical
  refine R.quantumSerre_commute q (κ := opK R q) (c := coeff R q)
    (fun γ l => LinearMap.ext fun x => opK_opF γ l x) (fun l => LinearMap.ext fun x => ?_)
    (fun l j hlj => LinearMap.ext fun x => ?_) h l
  · simp [Module.End.mul_apply, opE_opF]
  · simp [Module.End.mul_apply, opE_opF, hlj]

lemma opE_preserves (l : I) : serreSpan R q ≤ (serreSpan R q).comap (opE R q l) :=
  serreSpan_le_comap fun w i j z h => by
    classical
    induction w with
    | nil =>
      rw [opFWord_nil, ← Module.End.mul_apply, opE_serre h]
      exact serre_mem (w := []) h _
    | cons m w ih =>
      rw [opFWord_cons, opE_opF]
      refine add_mem (opF_preserves m ih) ?_
      split_ifs
      · exact Submodule.smul_mem _ _
          (sub_mem (opK_preserves _ (serre_mem h z)) (opK_preserves _ (serre_mem h z)))
      · exact zero_mem _

/-! ### The Serre relations of the `E i` hold in the model -/

lemma opE_pow_nil (i : I) (γ : X) (n : ℕ) (y : Pos D q) :
    (opE R q i ^ n) (single ([], γ) y) =
      ((q ^ (-((n : ℤ) * ((D.d i : ℤ) * R.coroot i γ))) : kˣ) : k) •
        single ([], γ) (theta D q i ^ n * y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_smul, opE_nil, smul_smul, ← Units.val_mul,
      ← zpow_add, pow_succ', mul_assoc]
    congr 3
    push_cast
    ring

lemma quantumSerre_opE {i j : I} (h : i ≠ j) (z : Carrier R q) :
    D.quantumSerre q (opE R q) i j z = 0 := by
  classical
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [ha, hb]
  | single t y =>
    obtain ⟨w, γ⟩ := t
    induction w with
    | nil =>
      obtain ⟨n, _, hr⟩ := D.exists_a_eq_neg h
      have hs : D.quantumSerre q (opE R q) i j (single ([], γ) y) =
          ((q ^ (-((((n + 1 : ℕ) : ℤ)) * ((D.d i : ℤ) * R.coroot i γ) +
            (D.d j : ℤ) * R.coroot j γ)) : kˣ) : k) •
            single ([], γ) (D.quantumSerre q (theta D q) i j * y) := by
        simp only [CartanDatum.quantumSerre, hr, LinearMap.coe_sum, Finset.sum_apply,
          LinearMap.smul_apply, Module.End.mul_apply, Finset.sum_mul, single_finsetSum,
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun s hs => ?_
        have := Finset.mem_range.1 hs
        rw [opE_pow_nil, map_smul, opE_nil, map_smul, map_smul, opE_pow_nil]
        simp only [smul_mul_assoc, ← smul_single, smul_smul, mul_assoc]
        congr 1
        rw [mul_comm ((q ^ (-((((n + 1 : ℕ) : ℤ)) * ((D.d i : ℤ) * R.coroot i γ) +
          (D.d j : ℤ) * R.coroot j γ)) : kˣ) : k)]
        simp only [mul_assoc, ← Units.val_mul, ← zpow_add]
        congr 4
        rw [Nat.cast_sub (by omega)]
        ring
      rw [hs, quantumSerre_theta q h, zero_mul, single_zero, smul_zero]
    | cons l w ih =>
      have := R.quantumSerre_commute q (e := opF R q) (f := opE R q) (κ := fun γ => opK R q (-γ))
        (c := coeff R q)
        (fun γ l => LinearMap.ext fun x => by simp [Module.End.mul_apply, opK_opE])
        (fun m => LinearMap.ext fun x => by
          simp [Module.End.mul_apply, opE_opF, smul_sub])
        (fun m m' hm => LinearMap.ext fun x => by
          simp [Module.End.mul_apply, opE_opF, Ne.symm hm]) h l
      rw [← opF_single, ← Module.End.mul_apply, ← this, Module.End.mul_apply, ih, map_zero]

variable (R q)

/-- An operator that preserves the Serre span, on the quotient. -/
def onQuotient (T : Carrier R q →ₗ[k] Carrier R q)
    (hT : serreSpan R q ≤ (serreSpan R q).comap T) :
    Module.End k (Carrier R q ⧸ serreSpan R q) :=
  (serreSpan R q).mapQ _ T hT

@[simp] lemma onQuotient_mk (T : Carrier R q →ₗ[k] Carrier R q)
    (hT : serreSpan R q ≤ (serreSpan R q).comap T) (z : Carrier R q) :
    onQuotient R q T hT (Submodule.Quotient.mk z) = Submodule.Quotient.mk (T z) := rfl

lemma quantumSerre_onQuotient (T : I → Module.End k (Carrier R q))
    (hT : ∀ l, serreSpan R q ≤ (serreSpan R q).comap (T l)) (i j : I) (z : Carrier R q) :
    D.quantumSerre q (fun l => onQuotient R q (T l) (hT l)) i j (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (D.quantumSerre q T i j z) := by
  have hpow : ∀ (l : I) (m : ℕ) (y : Carrier R q),
      (onQuotient R q (T l) (hT l) ^ m) (Submodule.Quotient.mk y) =
        Submodule.Quotient.mk ((T l ^ m) y) := by
    intro l m y
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, pow_succ', Module.End.mul_apply,
        onQuotient_mk]
  simp only [CartanDatum.quantumSerre, LinearMap.sum_apply, LinearMap.smul_apply,
    Module.End.mul_apply, hpow, onQuotient_mk]
  simp only [← Submodule.mkQ_apply, map_sum, map_smul]

/-- The representation of the quantum group on the model. -/
def repr : QuantumGroup R q →ₐ[k] Module.End k (Carrier R q ⧸ serreSpan R q) :=
  QuantumGroup.lift (fun i => onQuotient R q (opE R q i) (opE_preserves i))
    (fun i => onQuotient R q (opF R q i) (opF_preserves i))
    (fun μ => onQuotient R q (opK R q μ) (opK_preserves μ)) fun a b h => by
    classical
    cases h with
    | serre_E i j hij =>
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      exact (quantumSerre_onQuotient R q (opE R q) opE_preserves i j x).trans
        (congrArg Submodule.Quotient.mk (quantumSerre_opE hij x))
    | serre_F i j hij =>
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      exact (quantumSerre_onQuotient R q (opF R q) opF_preserves i j x).trans
        ((Submodule.Quotient.mk_eq_zero _).2 (serre_mem (w := []) hij x))
    | K_zero =>
      exact Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg Submodule.Quotient.mk (opK_zero x))
    | K_add γ δ =>
      exact Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg Submodule.Quotient.mk (opK_opK γ δ x))
    | K_mul_E γ i =>
      exact Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg Submodule.Quotient.mk (opK_opE γ i x))
    | K_mul_F γ i =>
      exact Submodule.linearMap_qext _ (LinearMap.ext fun x =>
        congrArg Submodule.Quotient.mk (opK_opF γ i x))
    | E_mul_F_self i =>
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      refine congrArg Submodule.Quotient.mk (?_ : opE R q i (opF R q i x) -
        opF R q i (opE R q i x) = coeff R q i • (opK R q (R.root i) x - opK R q (-R.root i) x))
      rw [opE_opF, if_pos rfl]
      abel
    | E_mul_F_ne i j hij =>
      refine Submodule.linearMap_qext _ (LinearMap.ext fun x => ?_)
      refine congrArg Submodule.Quotient.mk (?_ : opE R q i (opF R q j x) =
        opF R q j (opE R q i x))
      rw [opE_opF, if_neg hij, add_zero]

@[simp] lemma repr_E_mk (i : I) (z : Carrier R q) :
    repr R q (QuantumGroup.E i) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (opE R q i z) := by
  simp [repr]

@[simp] lemma repr_F_mk (i : I) (z : Carrier R q) :
    repr R q (QuantumGroup.F i) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (opF R q i z) := by
  simp [repr]

@[simp] lemma repr_K_mk (μ : X) (z : Carrier R q) :
    repr R q (QuantumGroup.K μ) (Submodule.Quotient.mk z) =
      Submodule.Quotient.mk (opK R q μ z) := by
  simp [repr]

end Canon.RootDatum.TriangularModel

end
