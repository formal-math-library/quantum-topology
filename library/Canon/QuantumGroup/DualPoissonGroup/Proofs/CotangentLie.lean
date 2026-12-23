/-
The cotangent Lie algebra of the l-centre at the identity is the semisimple Lie algebra.
-/
import Canon.Lemmas.QuantumGroup.DCK.LinearBracket
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.SerreFaithful
import Canon.QuantumGroup.SemisimpleFrobenius.Proofs.Dimension

/-!
# The linearisation of `Z₀` at the identity is `𝔤`

The classes of the `E_i ^ l`, of multiples of the `F_i ^ l` and of the `K_i ^ l - 1` obey Serre's
relations in the cotangent space: the relations say that there is no vector in a degree which is
not a root.

## Main results

* `Uq.exists_isSerreFamily_cotangent`: the Serre family.
* `Uq.exists_linearEquiv_cotangent`: the isomorphism with Serre's Lie algebra.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent Canon.SerreAlgebra

namespace QuantumGroup

namespace Uq

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {k : Type v} [Field k] [CharZero k]
  {C : CartanDatum I} {w : List I}

omit [Fintype I] [DecidableEq I] [CharZero k] in
/-- A vector of the lattice that a word sends to one with coefficients of both signs is not a
root. -/
theorem rootCoordinateWeight_ne_of_mixed {δ : I →₀ ℤ} {i j : I} (x : List I)
    (hi : C.wordProd x δ i < 0) (hj : 0 < C.wordProd x δ j)
    (p : Fin w.length ⊕ Fin w.length) : rootCoordinateWeight C w p ≠ δ := by
  intro h
  rcases wordProd_rootCoordinateWeight_nonneg_or_nonpos (C := C) p x with h1 | h1 <;>
    rw [h] at h1
  · exact absurd (h1 i) (by simpa using hi)
  · exact absurd (h1 j) (by simpa using hj)

variable {ζ : kˣ} {l : ℕ} (hC : C.IsFiniteType) (hl : 1 < l) (hodd : Odd l)
  (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l) (hw : C.IsLongestWord w)

/-- The Lie ring structure of the cotangent space at the identity. -/
abbrev cotangentLieRing : LieRing ((Fin w.length → k) × (I → k) × (Fin w.length → k)) where
  bracket u v := linBracket hC hl hodd hd hζ hw u v
  add_lie u u' v := by simp
  lie_add u v v' := by simp
  lie_self u := linBracket_self hC hl hodd hd hζ hw u
  leibniz_lie u u' v := linBracket_jacobi hC hl hodd hd hζ hw u u' v

/-- The Lie algebra structure of the cotangent space at the identity. -/
abbrev cotangentLieAlgebra :
    @LieAlgebra k ((Fin w.length → k) × (I → k) × (Fin w.length → k)) _
      (cotangentLieRing hC hl hodd hd hζ hw) :=
  letI := cotangentLieRing hC hl hodd hd hζ hw
  { lie_smul := fun c u v => map_smul (linBracket hC hl hodd hd hζ hw u) c v }

include hC hl hodd hd hζ hw

/-- **The classes of `E_i ^ l`, `F_i ^ l` and `K_i ^ l - 1`, rescaled, form a Serre family.** -/
theorem exists_isSerreFamily_cotangent :
    ∃ (ρ : I → Fin w.length) (b : I → k), (∀ i, C.wordRoot w (ρ i) = Finsupp.single i 1) ∧
      (∀ i, b i ≠ 0) ∧
      letI := cotangentLieRing hC hl hodd hd hζ hw
      IsSerreFamily C.cartan ((Fin w.length → k) × (I → k) × (Fin w.length → k))
        (fun i => ((ζ : k) / ((l : k) * l * C.d i)) • torusVector k w (Finsupp.single i 1))
        (fun i => rootVec k w (.inl (ρ i))) (fun i => b i • rootVec k w (.inr (ρ i))) := by
  let _ := cotangentLieRing hC hl hodd hd hζ hw
  choose ρ hρ using fun j => hw.exists_wordRoot_eq_single C j
  choose c hc hXY using fun i => exists_linBracket_rootVec_neg hC hl hodd hd hζ hw (ρ i)
  set s : I → k := fun i => (ζ : k) / ((l : k) * l * C.d i)
  have hl0 : (l : k) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hd0 : ∀ i, (C.d i : k) ≠ 0 := fun i => Nat.cast_ne_zero.2 (C.d_pos i).ne'
  have hs : ∀ i, s i ≠ 0 := fun i => div_ne_zero ζ.ne_zero (mul_ne_zero (mul_ne_zero hl0 hl0) (hd0 i))
  refine ⟨ρ, fun i => s i / c i, hρ, fun i => div_ne_zero (hs i) (hc i), ?_⟩
  have hbr : ∀ u v : (Fin w.length → k) × (I → k) × (Fin w.length → k),
      ⁅u, v⁆ = linBracket hC hl hodd hd hζ hw u v := fun u v => rfl
  have hE : ∀ i ν, linBracket hC hl hodd hd hζ hw (rootVec k w (.inl (ρ i))) (torusVector k w ν) =
      torusEigenvalue k C ζ l (Finsupp.single i 1) ν • rootVec k w (.inl (ρ i)) := fun i ν => by
    rw [linBracket_rootVec_torusVector, rootCoordinateWeight, hρ]
  have hF : ∀ i ν, linBracket hC hl hodd hd hζ hw ((s i / c i) • rootVec k w (.inr (ρ i)))
      (torusVector k w ν) = torusEigenvalue k C ζ l (-Finsupp.single i 1) ν •
        ((s i / c i) • rootVec k w (.inr (ρ i))) := fun i ν => by
    rw [map_smul, LinearMap.smul_apply, linBracket_rootVec_torusVector, rootCoordinateWeight, hρ,
      smul_comm]
  have heig : ∀ i j, s i * torusEigenvalue k C ζ l (Finsupp.single j 1) (Finsupp.single i 1) =
      -(C.cartan i j : k) := fun i j => by
    rw [torusEigenvalue, C.latticeForm_comm, C.latticeForm_single_single, one_mul, one_mul,
      Units.val_inv_eq_inv_val]
    push_cast
    simp only [s]
    have := hd0 i
    have := ζ.ne_zero
    field_simp
  have hiter : ∀ (δi δj : I →₀ ℤ) (u v : (Fin w.length → k) × (I → k) × (Fin w.length → k)),
      (∀ ν, linBracket hC hl hodd hd hζ hw u (torusVector k w ν) =
        torusEigenvalue k C ζ l δi ν • u) →
      (∀ ν, linBracket hC hl hodd hd hζ hw v (torusVector k w ν) =
        torusEigenvalue k C ζ l δj ν • v) →
      ∀ (n : ℕ) ν, linBracket hC hl hodd hd hζ hw ((fun y => ⁅u, y⁆)^[n] v) (torusVector k w ν) =
        torusEigenvalue k C ζ l (n • δi + δj) ν • (fun y => ⁅u, y⁆)^[n] v := by
    intro δi δj u v hu hv n
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      intro ν
      rw [Function.iterate_succ_apply', succ_nsmul', add_assoc, hbr]
      exact linBracket_weight hC hl hodd hd hζ hw hu ih ν
  have hserre : ∀ i j, i ≠ j → ∀ z : ℤ, (z = 1 ∨ z = -1) →
      ∀ (u v : (Fin w.length → k) × (I → k) × (Fin w.length → k)),
      (∀ ν, linBracket hC hl hodd hd hζ hw u (torusVector k w ν) =
        torusEigenvalue k C ζ l (z • Finsupp.single i 1) ν • u) →
      (∀ ν, linBracket hC hl hodd hd hζ hw v (torusVector k w ν) =
        torusEigenvalue k C ζ l (z • Finsupp.single j 1) ν • v) →
      (fun y => ⁅u, y⁆)^[(-C.cartan i j).toNat] ⁅u, v⁆ = 0 := by
    intro i j hij z hz u v hu hv
    rw [← Function.iterate_succ_apply]
    refine eq_zero_of_weight hC hl hodd hd hζ hw
      (hiter _ _ u v hu hv ((-C.cartan i j).toNat + 1)) ?_ ?_
    · intro h
      have h1 := DFunLike.congr_fun h j
      simp [hij] at h1
      omega
    · have ha := C.cartan_nonpos i j hij
      have hn : (((-C.cartan i j).toNat : ℕ) : ℤ) = -C.cartan i j := Int.toNat_of_nonneg (by omega)
      intro p
      rcases hz with rfl | rfl
      · refine rootCoordinateWeight_ne_of_mixed [i] (i := i) (j := j) ?_ ?_ p <;>
          simp [CartanDatum.wordProd_cons, C.rootLatticeReflection_apply, C.simpleCoroot_single,
            C.cartan_diag, hij, hij.symm, hn, mul_comm]
        omega
      · refine rootCoordinateWeight_ne_of_mixed [i] (i := j) (j := i) ?_ ?_ p <;>
          simp [CartanDatum.wordProd_cons, C.rootLatticeReflection_apply, C.simpleCoroot_single,
            C.cartan_diag, hij, hij.symm, hn, mul_comm]
        omega
  refine ⟨fun i j => ?_, fun i => ?_, fun i j hij => ?_, fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · rw [hbr, map_smul, map_smul, LinearMap.smul_apply, linBracket_torusVector_torusVector,
      smul_zero, smul_zero]
  · rw [hbr, map_smul, hXY, hρ, smul_smul, div_mul_cancel₀ _ (hc i)]
  · refine eq_zero_of_weight hC hl hodd hd hζ hw (linBracket_weight hC hl hodd hd hζ hw (hE i) (hF j))
      ?_ fun p => rootCoordinateWeight_ne_of_mixed [] (i := j) (j := i) ?_ ?_ p
    · intro h
      have h1 := DFunLike.congr_fun h i
      simp [hij] at h1
    · simp [CartanDatum.wordProd_nil, hij.symm]
    · simp [CartanDatum.wordProd_nil, hij]
  · rw [hbr, map_smul, LinearMap.smul_apply, linBracket_swap, hE, smul_neg, smul_smul, heig,
      ← neg_smul, neg_neg, Int.cast_smul_eq_zsmul]
  · have hneg : torusEigenvalue k C ζ l (-Finsupp.single j 1) (Finsupp.single i 1) =
        -torusEigenvalue k C ζ l (Finsupp.single j 1) (Finsupp.single i 1) := by
      simp [torusEigenvalue]
    rw [hbr, map_smul (linBracket hC hl hodd hd hζ hw) _ (torusVector k w _), LinearMap.smul_apply,
      linBracket_swap, hF, hneg, neg_smul, neg_neg, smul_smul, heig, neg_smul,
      Int.cast_smul_eq_zsmul]
  · rcases eq_or_ne i j with rfl | hij
    · rw [C.cartan_diag]
      simp [hbr]
    · exact hserre i j hij 1 (Or.inl rfl) _ _ (by simpa using hE i) (by simpa using hE j)
  · rcases eq_or_ne i j with rfl | hij
    · rw [C.cartan_diag]
      simp [hbr]
    · exact hserre i j hij (-1) (Or.inr rfl) _ _ (by simpa using hF i) (by simpa using hF j)

/-- **The cotangent Lie algebra of `Z₀` at the identity is `𝔤`.** -/
theorem exists_linearEquiv_cotangent :
    ∃ φ : Matrix.ToLieAlgebra k C.cartan ≃ₗ[k]
        (Fin w.length → k) × (I → k) × (Fin w.length → k),
      (∀ a b, φ ⁅a, b⁆ = linBracket hC hl hodd hd hζ hw (φ a) (φ b)) ∧
        ∀ i, ∃ (r : Fin w.length) (b : k), C.wordRoot w r = Finsupp.single i 1 ∧ b ≠ 0 ∧
          φ (genE k C.cartan i) = rootVec k w (.inl r) ∧
          φ (genF k C.cartan i) = b • rootVec k w (.inr r) ∧
          φ (genH k C.cartan i) =
            ((ζ : k) / ((l : k) * l * C.d i)) • torusVector k w (Finsupp.single i 1) := by
  let _ := cotangentLieRing hC hl hodd hd hζ hw
  let _ := cotangentLieAlgebra hC hl hodd hd hζ hw
  obtain ⟨ρ, b, hρ, hb, hfam⟩ := exists_isSerreFamily_cotangent hC hl hodd hd hζ hw
  set σ := Canon.SerreAlgebra.lift (k := k) hfam
  have hgen := fun i => Canon.SerreAlgebra.lift_gen (k := k) hfam i
  have hne : ∀ p, rootVec k w p ≠ 0 := by
    rintro (r | r) h
    · rw [rootVec_inl] at h
      simpa using congrFun (congrArg (fun u : (Fin w.length → k) × (I → k) × _ => u.2.2) h) r
    · rw [rootVec_inr] at h
      simpa using congrFun (congrArg (fun u : _ × (I → k) × (Fin w.length → k) => u.1) h) r
  have hinj : Function.Injective σ := C.injective_of_gen_ne_zero hC σ
    (fun i => by rw [(hgen i).2.1]; exact hne _)
    (fun i => by rw [(hgen i).2.2]; exact smul_ne_zero (hb i) (hne _))
  have : FiniteDimensional k (Matrix.ToLieAlgebra k C.cartan) :=
    FiniteDimensional.of_injective σ.toLinearMap hinj
  have hrank : Module.finrank k (Matrix.ToLieAlgebra k C.cartan) =
      Module.finrank k ((Fin w.length → k) × (I → k) × (Fin w.length → k)) := by
    rw [CartanDatum.finrank_toLieAlgebra hC hw, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_pi, Module.finrank_pi, Fintype.card_fin]
    ring
  exact ⟨σ.toLinearMap.linearEquivOfInjective hinj hrank, fun x y => σ.map_lie x y, fun i =>
    ⟨ρ i, b i, hρ i, hb i, (hgen i).2.1, (hgen i).2.2, (hgen i).1⟩⟩

end Uq

end QuantumGroup
