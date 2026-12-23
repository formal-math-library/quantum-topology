import Canon.Other.Proofs.Lemmas.QuantumGroup.Crystal.Simple
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix.Bijective
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorPairing

/-!
# Spanning by standard vectors and nondegeneracy of the twisted form

The standard vectors span the tensor product over `ℚ(q)`, the iterated quasi-R-matrix is
bijective, and a vector that pairs to zero with every vector, or
every standard vector, in the second argument of the twisted form is zero.
-/

noncomputable section

open TensorProduct

namespace Canon.QuantumGroup

universe u

variable {I : Type u} {D : CartanDatum I}

/-- The q-Shapovalov form is the polarisation after the bar involution. -/
lemma shapovalovForm_eq_polarisation {n : I → ℕ} (v w : HighestWeightModule D n) :
    shapovalovForm D n v w = polarisation D n (highestWeightBar D n v) w := by
  obtain ⟨u, rfl⟩ := HighestWeightModule.mk_surjective v
  rw [shapovalovForm_mk, highestCoefficient_tau_smul]

/-- The q-Shapovalov form of one module is nondegenerate. -/
theorem eq_zero_of_shapovalovForm_eq_zero {n : I → ℕ} {v : HighestWeightModule D n}
    (h : ∀ w, shapovalovForm D n v w = 0) : v = 0 := by
  rw [← highestWeightBar_involutive v, polarisation_self_eq_zero
    ((shapovalovForm_eq_polarisation v _).symm.trans (h _)), map_zero]

namespace HighestWeightTensor

/-- The iterated quasi-R-matrix is surjective. -/
theorem iteratedQuasiRMatrix_surjective : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    Function.Surjective (iteratedQuasiRMatrix D n)
  | 0, _ => fun z => ⟨z, rfl⟩
  | _ + 1, n => (snoc D n).surjective.comp <|
      (LinearMap.rTensor_surjective _ (iteratedQuasiRMatrix_surjective (Fin.init n))).comp <|
        (quasiRMatrixAction_surjective _ _).comp (snoc D n).symm.surjective

/-- The iterated quasi-R-matrix is injective. -/
theorem iteratedQuasiRMatrix_injective : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    Function.Injective (iteratedQuasiRMatrix D n)
  | 0, _ => fun _ _ h => h
  | _ + 1, n => (snoc D n).injective.comp <|
      (Module.Flat.rTensor_preserves_injective_linearMap _
        (iteratedQuasiRMatrix_injective (Fin.init n))).comp <|
        (quasiRMatrixAction_injective _ _).comp (snoc D n).symm.injective

/-- The iterated quasi-R-matrix is bijective. -/
theorem iteratedQuasiRMatrix_bijective {ℓ : ℕ} (n : Fin ℓ → I → ℕ) :
    Function.Bijective (iteratedQuasiRMatrix D n) :=
  ⟨iteratedQuasiRMatrix_injective n, iteratedQuasiRMatrix_surjective n⟩

/-- The twisted form has no kernel in the first argument. -/
theorem eq_zero_of_quasiRTwistedForm_eq_zero : ∀ {ℓ : ℕ} {n : Fin ℓ → I → ℕ}
    {v : HighestWeightTensor D n}, (∀ w, quasiRTwistedForm D n v w = 0) → v = 0 := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n v h
    obtain ⟨a, rfl⟩ := (empty D n).surjective v
    have ha := h (empty D n 1)
    rw [quasiRTwistedForm_empty, mul_one] at ha
    rw [← barQ_barQ a, ha, map_zero, map_zero]
  | succ m ih =>
    intro n v h
    obtain ⟨t, rfl⟩ := (snoc D n).surjective v
    classical
    set b := Module.Basis.ofVectorSpace (RatFunc ℚ) (HighestWeightModule D (n (Fin.last m)))
    obtain ⟨c, rfl⟩ := TensorProduct.eq_repr_basis_right b t
    have hzero : ∀ (y : HighestWeightTensor D (Fin.init n))
        (a : HighestWeightModule D (n (Fin.last m))),
        c.sum (fun k x => quasiRTwistedForm D (Fin.init n) x y *
          shapovalovForm D (n (Fin.last m)) (b k) a) = 0 := by
      intro y a
      obtain ⟨z, hz⟩ := quasiRMatrixAction_surjective (action D (Fin.init n)) (n (Fin.last m))
        (y ⊗ₜ a)
      have e := h (snoc D n z)
      simp only [Finsupp.sum, map_sum, LinearMap.sum_apply, quasiRTwistedForm_snoc, hz,
        productFunctional_tmul] at e
      exact e
    have hc : c = 0 := by
      ext k
      refine ih fun y => ?_
      have hv : c.sum (fun k x => barQ (quasiRTwistedForm D (Fin.init n) x y) • b k) = 0 :=
        eq_zero_of_shapovalovForm_eq_zero fun a => by
          simpa [Finsupp.sum, map_sum, LinearMap.sum_apply, map_smulₛₗ] using hzero y a
      have hk := linearIndependent_iff'.1 b.linearIndependent c.support _ hv k
      by_cases hm : k ∈ c.support
      · have h0 := hk hm
        rw [← barQ_barQ (quasiRTwistedForm D (Fin.init n) (c k) y), h0, map_zero]
      · simp [Finsupp.notMem_support_iff.1 hm]
    simp [hc]

/-- Lowering generators preserve the span of the standard vectors. -/
lemma F_smul_mem_span_standardVector {ℓ : ℕ} {n : Fin ℓ → I → ℕ} (i : I)
    {z : HighestWeightTensor D n}
    (hz : z ∈ Submodule.span (RatFunc ℚ) (Set.range (standardVector D n))) :
    (F i : QuantumGroup D.rootLattice qVar) • z ∈
      Submodule.span (RatFunc ℚ) (Set.range (standardVector D n)) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨w, rfl⟩ := hz
    exact Submodule.subset_span ⟨w ++ [some i], standardVector_append_some n w i⟩
  | zero => simp
  | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  | smul c a _ ha => rw [smul_comm]; exact Submodule.smul_mem _ c ha

/-- The standard vectors span the tensor product over `ℚ(q)`. -/
theorem span_standardVector : ∀ {ℓ : ℕ} (n : Fin ℓ → I → ℕ),
    Submodule.span (RatFunc ℚ) (Set.range (standardVector D n)) = ⊤ := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro n
    refine eq_top_iff.2 fun z _ => ?_
    obtain ⟨a, rfl⟩ := (empty D n).surjective z
    rw [← mul_one a, ← smul_eq_mul, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], standardVector_nil n⟩)
  | succ m ih =>
    intro n
    set S := Submodule.span (RatFunc ℚ) (Set.range (standardVector D n))
    suffices key : ∀ (w : List I) (x : HighestWeightTensor D (Fin.init n)),
        snoc D n (x ⊗ₜ projHighestWeight D (n (Fin.last m))
          (w.map NegativeHalf.theta).prod) ∈ S by
      refine eq_top_iff.2 fun z _ => ?_
      obtain ⟨t, rfl⟩ := (snoc D n).surjective z
      induction t using TensorProduct.induction_on with
      | zero => simp
      | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)
      | tmul x y =>
        obtain ⟨p, rfl⟩ := projHighestWeight_surjective y
        have hp : p ∈ ⨆ ν, NegativeHalf.weightSpace (D := D) ν := by
          rw [NegativeHalf.iSup_weightSpace]; trivial
        refine Submodule.iSup_induction _ (motive := fun p => snoc D n (x ⊗ₜ
          projHighestWeight D (n (Fin.last m)) p) ∈ S) hp (fun ν q hq => ?_) (by simp)
          fun a b ha hb => by rw [map_add, tmul_add, map_add]; exact add_mem ha hb
        induction hq using Submodule.span_induction with
        | mem q hq =>
          obtain ⟨w, -, rfl⟩ := hq
          exact key w x
        | zero => simp
        | add a b _ _ ha hb => rw [map_add, tmul_add, map_add]; exact add_mem ha hb
        | smul c a _ ha =>
          rw [map_smul, tmul_smul, map_smul]
          exact Submodule.smul_mem _ c ha
    intro w
    induction w with
    | nil =>
      intro x
      have hx : x ∈ Submodule.span (RatFunc ℚ) (Set.range (standardVector D (Fin.init n))) := by
        rw [ih]; trivial
      rw [List.map_nil, List.prod_nil, projHighestWeight_one]
      induction hx using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨z, rfl⟩ := hx
        exact Submodule.subset_span ⟨z ++ [none], standardVector_append_none n z⟩
      | zero => simp
      | add a b _ _ ha hb => rw [add_tmul, map_add]; exact add_mem ha hb
      | smul c a _ ha => rw [← smul_tmul', map_smul]; exact Submodule.smul_mem _ c ha
    | cons l w ihw =>
      intro x
      set y := projHighestWeight D (n (Fin.last m)) (w.map NegativeHalf.theta).prod with hy
      have hwl := degreeSpace_le_weightLine D (n (Fin.last m)) l (NegativeHalf.wordWeight w)
        ⟨_, NegativeHalf.prod_mem_weightSpace w, rfl⟩
      rw [mem_weightLine] at hwl
      obtain ⟨c, hc⟩ : ∃ c : RatFunc ℚ,
          (K (-D.rootLattice.root l) : QuantumGroup D.rootLattice qVar) • y = c • y := by
        refine ⟨((((qVar ^ D.d l) ^ degreeWeight D (n (Fin.last m))
          (NegativeHalf.wordWeight w) l)⁻¹ : (RatFunc ℚ)ˣ) : RatFunc ℚ), ?_⟩
        have e := congrArg
          ((K (-D.rootLattice.root l) : QuantumGroup D.rootLattice qVar) • ·) hwl
        simp only [← mul_smul, Ki_eq, K_neg_mul_K, one_smul] at e
        rw [smul_comm, ← hy] at e
        conv_rhs => rw [e, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
      rw [List.map_cons, List.prod_cons, projHighestWeight_theta_mul, ← hy]
      have e : snoc D n (x ⊗ₜ ((F l : QuantumGroup D.rootLattice qVar) • y)) =
          (F l : QuantumGroup D.rootLattice qVar) • snoc D n (x ⊗ₜ y) -
            c • snoc D n (((F l : QuantumGroup D.rootLattice qVar) • x) ⊗ₜ y) := by
        have e₂ := F_smul_snoc (n := n) l x y
        rw [hc, tmul_smul, map_smul] at e₂
        rw [e₂, add_sub_cancel_left]
      rw [e]
      exact sub_mem (F_smul_mem_span_standardVector l (ihw x))
        (Submodule.smul_mem _ _ (ihw _))

/-- A vector orthogonal to every standard vector is zero. -/
theorem eq_zero_of_forall_standardVector {ℓ : ℕ} {n : Fin ℓ → I → ℕ}
    {v : HighestWeightTensor D n}
    (h : ∀ z, quasiRTwistedForm D n v (standardVector D n z) = 0) : v = 0 :=
  eq_zero_of_quasiRTwistedForm_eq_zero fun w => by
    have hw : w ∈ Submodule.span (RatFunc ℚ) (Set.range (standardVector D n)) := by
      rw [span_standardVector]; trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨z, rfl⟩ := hw
      exact h z
    | zero => simp
    | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
    | smul c a _ ha => rw [map_smul, ha, smul_zero]

end HighestWeightTensor

end Canon.QuantumGroup

end
