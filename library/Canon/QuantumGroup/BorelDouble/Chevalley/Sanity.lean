/-
Tests for the Chevalley generators of the Drinfeld double of a quantum Borel subalgebra.
-/
import Canon.Lemmas.QuantumGroup.BorelDouble.Triangular
import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanExtension
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingValues
import Canon.QuantumGroup.BorelDouble.Chevalley
import Canon.QuantumGroup.BorelDouble.Coproduct
import Canon.QuantumGroup.BorelDouble.Sanity
import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Data.Complex.Basic

/-!
# Tests: the Chevalley generators

They satisfy the standard relations and coproduct, become the standard generators of
`U_q(sl_(n+1))`, are rescaled back to the generators of Schrader and Shapiro, have the images of
p.13 divided by `q - q⁻¹`, vanish at `q = ±1` by default, and are not `0` at a formal `q` nor at
`q = 4`.
-/

namespace QuantumGroup.BorelDouble.ChevalleySanity

variable {k : Type*} [Field k] {q : kˣ} {n : ℕ}

/-- `(q - q⁻¹)` times a Chevalley generator is the generator of Schrader and Shapiro. -/
theorem sub_smul_chevalley (h : (q : k) - (q⁻¹ : kˣ) ≠ 0) (i : Fin n) :
    ((q : k) - (q⁻¹ : kˣ)) • chevalleyE k q n i = E k q n i ∧
      ((q : k) - (q⁻¹ : kˣ)) • chevalleyF k q n i = F k q n i :=
  ⟨by rw [chevalleyE, smul_smul, mul_inv_cancel₀ h, one_smul],
    by rw [chevalleyF, smul_smul, mul_inv_cancel₀ h, one_smul]⟩

/-- The standard relation `[E i, F i] = (K i - K' i) / (q - q⁻¹)`. -/
theorem chevalley_commutator (h : (q : k) - (q⁻¹ : kˣ) ≠ 0) (i : Fin n) :
    ((q : k) - (q⁻¹ : kˣ)) • (chevalleyE k q n i * chevalleyF k q n i -
        chevalleyF k q n i * chevalleyE k q n i) = K k q n i - K' k q n i := by
  have hrel := mk_eq_of_rel (Rel.E_F (k := k) (q := q) i)
  rw [map_sub, map_mul, map_mul, map_smul, map_sub] at hrel
  rw [chevalleyE, chevalleyF, smul_mul_smul_comm, smul_mul_smul_comm, ← smul_sub, smul_smul]
  rw [show E k q n i * F k q n i - F k q n i * E k q n i = _ from hrel, smul_smul]
  rw [show ((q : k) - (q⁻¹ : kˣ)) * (((q : k) - (q⁻¹ : kˣ))⁻¹ * ((q : k) - (q⁻¹ : kˣ))⁻¹) *
    ((q : k) - (q⁻¹ : kˣ)) = 1 by field_simp]
  exact one_smul _ _

/-- For `q = ±1` the generators are `0` by default. -/
theorem chevalley_eq_zero (h : (q : k) = (q⁻¹ : kˣ)) (i : Fin n) :
    chevalleyE k q n i = 0 ∧ chevalleyF k q n i = 0 := by
  simp only [chevalleyE, chevalleyF, ← h, sub_self, inv_zero, zero_smul, and_self]

/-- The unit `2` of `ℂ`, so that `q = 4`. -/
noncomputable def two : ℂˣ := Units.mk0 2 two_ne_zero

/-- At `q = 4` the generators are not `0`: their images in the quantum torus are not. -/
theorem chevalley_ne_zero :
    chevalleyE ℂ (two ^ 2) 1 0 ≠ 0 ∧ chevalleyF ℂ (two ^ 2) 1 0 ≠ 0 := by
  have hc : ((two ^ 2 : ℂˣ) : ℂ) - ((two ^ 2)⁻¹ : ℂˣ) ≠ 0 := by norm_num [two]
  have hK : K ℂ (two ^ 2) 1 0 ≠ K' ℂ (two ^ 2) 1 0 := fun h => by
    have h' := congrArg
      (ClusterRealisation.embedding two ⟨Complex.I, Complex.I_mul_I⟩).1 h
    rw [(ClusterRealisation.embedding_values _ _ 0).2.2.1,
      (ClusterRealisation.embedding_values _ _ 0).2.2.2, ClusterRealisation.imageK,
      ClusterRealisation.imageK', ← Skein.QuantumTorus.basis_apply,
      ← Skein.QuantumTorus.basis_apply] at h'
    have := (Skein.QuantumTorus.basis _ _).injective h'
    revert this
    decide +kernel
  refine ⟨fun h => hK (sub_eq_zero.1 ?_), fun h => hK (sub_eq_zero.1 ?_)⟩ <;>
  · rw [← chevalley_commutator hc 0, h]
    simp

/-- The relation `[E i, F j] = δ i j (K i - K' i) / (q - q⁻¹)` for every two nodes. -/
theorem chevalley_bracket (h : (q : k) - (q⁻¹ : kˣ) ≠ 0) (i j : Fin n) :
    chevalleyE k q n i * chevalleyF k q n j - chevalleyF k q n j * chevalleyE k q n i =
      if i = j then ((q : k) - (q⁻¹ : kˣ))⁻¹ • (K k q n i - K' k q n i) else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [if_pos rfl, ← chevalley_commutator h i, smul_smul, inv_mul_cancel₀ h, one_smul]
  · have hrel : E k q n i * F k q n j = F k q n j * E k q n i := by
      simpa [E, F] using mk_eq_of_rel (Rel.E_F_ne (k := k) (q := q) i j hij)
    rw [if_neg hij, chevalleyE, chevalleyF, smul_mul_smul_comm, smul_mul_smul_comm, hrel,
      mul_comm, sub_self]

/-- `K i E j = q ^ a i j E j K i` and `K i F j = q ^ (- a i j) F j K i`, as for the standard
generators. -/
theorem K_mul_chevalley (i j : Fin n) :
    K k q n i * chevalleyE k q n j =
        ((q ^ CartanMatrix.A n i j : kˣ) : k) • (chevalleyE k q n j * K k q n i) ∧
      K k q n i * chevalleyF k q n j =
        ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (chevalleyF k q n j * K k q n i) := by
  have hE : K k q n i * E k q n j =
      ((q ^ CartanMatrix.A n i j : kˣ) : k) • (E k q n j * K k q n i) := by
    simpa [K, E] using mk_eq_of_rel (Rel.K_E (k := k) (q := q) i j)
  have hF : K k q n i * F k q n j =
      ((q ^ (-CartanMatrix.A n i j) : kˣ) : k) • (F k q n j * K k q n i) := by
    simpa [K, F] using mk_eq_of_rel (Rel.K_F (k := k) (q := q) i j)
  simp only [chevalleyE, chevalleyF, mul_smul_comm, smul_mul_assoc, hE, hF]
  exact ⟨smul_comm _ _ _, smul_comm _ _ _⟩

/-- The standard coproduct: `Δ E = E ⊗ 1 + K ⊗ E` and `Δ F = F ⊗ K' + 1 ⊗ F`. -/
theorem comul_chevalley (i : Fin n) :
    comul k q n (chevalleyE k q n i) =
        chevalleyE k q n i ⊗ₜ[k] 1 + K k q n i ⊗ₜ[k] chevalleyE k q n i ∧
      comul k q n (chevalleyF k q n i) =
        chevalleyF k q n i ⊗ₜ[k] K' k q n i + 1 ⊗ₜ[k] chevalleyF k q n i := by
  have hc : ∀ x, comul k q n (mk k q n (FreeAlgebra.ι k x)) = comulGen k q n x := fun x =>
    (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ x)
  rw [chevalleyE, chevalleyF, map_smul, map_smul, E, F, hc, hc]
  simp only [comulGen, E, F, smul_add, TensorProduct.smul_tmul', TensorProduct.tmul_smul, and_self]

/-- Where `q - q⁻¹ ≠ 0`, in `U_q(sl_(n+1))` these are the standard generators: an isomorphism from
the standard `U_q` of type A takes its `E i`, `F i`, `K i` to theirs. -/
theorem toUq_chevalley (k : Type) [Field k] (q : kˣ) (h : (q : k) - (q⁻¹ : kˣ) ≠ 0) :
    ∃ Φ : Uq k q (RootDatum.rootLattice (CartanDatum.typeA n)) ≃ₐ[k] UqSlSucc k q n, ∀ i,
      Φ (Uq.E k q _ i) = toUq k q n (chevalleyE k q n i) ∧
      Φ (Uq.F k q _ i) = toUq k q n (chevalleyF k q n i) ∧
      Φ (Uq.K k q (RootDatum.rootLattice (CartanDatum.typeA n)) (Finsupp.single i 1)) =
        toUq k q n (K k q n i) := by
  obtain ⟨Φ, hΦ⟩ := BorelDoubleSanity.exists_uq_algEquiv (q := q) (n := n) h
  refine ⟨Φ, fun i => ⟨?_, ?_, (hΦ i).2.2⟩⟩
  · rw [chevalleyE, map_smul, ← (hΦ i).1, inv_smul_smul₀ h]
  · rw [chevalleyF, map_smul, ← (hΦ i).2.1, inv_smul_smul₀ h]

/-- Their images under the embedding of p.13 are `√(-1) / (q - q⁻¹)` times the sums along the
paths, those of the theorem. -/
theorem embedding_chevalley (v : kˣ) (I : {I : k // I * I = -1}) (i : Fin n) :
    (ClusterRealisation.embedding v I).1 (chevalleyE k (v ^ 2) n i) =
        ((I : k) / (((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ))) •
          ClusterRealisation.pathImage v false i ∧
      (ClusterRealisation.embedding v I).1 (chevalleyF k (v ^ 2) n i) =
        ((I : k) / (((v ^ 2 : kˣ) : k) - ((v ^ 2)⁻¹ : kˣ))) •
          ClusterRealisation.pathImage v true i.rev := by
  obtain ⟨hE, hF, -, -⟩ := ClusterRealisation.embedding_values v I i
  rw [chevalleyE, chevalleyF, map_smul, map_smul, hE, hF, ClusterRealisation.imageE,
    ClusterRealisation.imageF, smul_smul, smul_smul]
  exact ⟨by ring_nf, by ring_nf⟩

/-- At `q = 4` the coefficient of `X₁` in the image of the Chevalley `E` of `sl₂` is `4 i / 15`, and
so is that of `X₃` in the image of `F`. -/
theorem embedding_chevalley_coeff :
    (Skein.QuantumTorus.basis two (Cluster.quiverForm (ClusterRealisation.discMatrix 1))).repr
        ((ClusterRealisation.embedding two ⟨Complex.I, Complex.I_mul_I⟩).1
          (chevalleyE ℂ (two ^ 2) 1 0))
        (ClusterRealisation.pathExponent false (0 : Fin 1) 1) = 4 / 15 * Complex.I ∧
      (Skein.QuantumTorus.basis two (Cluster.quiverForm (ClusterRealisation.discMatrix 1))).repr
        ((ClusterRealisation.embedding two ⟨Complex.I, Complex.I_mul_I⟩).1
          (chevalleyF ℂ (two ^ 2) 1 0))
        (ClusterRealisation.pathExponent true (0 : Fin 1) 1) = 4 / 15 * Complex.I := by
  obtain ⟨hE, hF⟩ := embedding_chevalley two ⟨Complex.I, Complex.I_mul_I⟩ (0 : Fin 1)
  rw [hE, hF, show ((0 : Fin 1).rev) = 0 from rfl]
  refine ⟨?_, ?_⟩ <;>
  · simp only [ClusterRealisation.pathImage,
      show Finset.Icc 1 (2 * ((0 : Fin 1) : ℕ) + 2) = {1, 2} by decide,
      Finset.sum_pair (show (1 : ℕ) ≠ 2 by decide), ← Skein.QuantumTorus.basis_apply, smul_add,
      map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.single_eq_same]
    rw [Finsupp.single_eq_of_ne (by decide +kernel)]
    norm_num [two]
    ring

/-- The source's setting: over `k = ℂ(v)`, `v` formal and `q = v ^ 2`, one has `q - q⁻¹ ≠ 0` and
the Chevalley generators are not `0`, for every `n` and every node. -/
theorem chevalley_formal (v : (RatFunc ℂ)ˣ) (hv : (v : RatFunc ℂ) = RatFunc.X) (i : Fin n) :
    (((v ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) - ((v ^ 2)⁻¹ : (RatFunc ℂ)ˣ)) ≠ 0 ∧
      chevalleyE (RatFunc ℂ) (v ^ 2) n i ≠ 0 ∧ chevalleyF (RatFunc ℂ) (v ^ 2) n i ≠ 0 := by
  have hX : ∀ m : ℕ, 0 < m → (v : RatFunc ℂ) ^ m ≠ 1 := fun m hm e => by
    have h' := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℂ
      (show algebraMap (Polynomial ℂ) (RatFunc ℂ) (Polynomial.X ^ m) =
        algebraMap (Polynomial ℂ) (RatFunc ℂ) 1 by
        rw [map_pow, map_one, RatFunc.algebraMap_X, ← hv, e]))
    simp [hm.ne'] at h'
  have hc : (((v ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) - ((v ^ 2)⁻¹ : (RatFunc ℂ)ˣ)) ≠ 0 := fun h => by
    have h' := congrArg (fun x => ((v ^ 2 : (RatFunc ℂ)ˣ) : RatFunc ℂ) * x) (sub_eq_zero.1 h)
    simp only [Units.mul_inv, ← sq] at h'
    rw [Units.val_pow_eq_pow_val, ← pow_mul] at h'
    exact hX _ (by norm_num) h'
  have hK : K (RatFunc ℂ) (v ^ 2) n i ≠ K' (RatFunc ℂ) (v ^ 2) n i := by
    let I : {I : RatFunc ℂ // I * I = -1} := ⟨RatFunc.C Complex.I, by
      rw [← map_mul, Complex.I_mul_I, map_neg, map_one]⟩
    intro h
    have h' := congrArg ((ClusterRealisation.embedding v I).1) h
    rw [(ClusterRealisation.embedding_values _ _ i).2.2.1,
      (ClusterRealisation.embedding_values _ _ i).2.2.2, ClusterRealisation.imageK,
      ClusterRealisation.imageK', ← Skein.QuantumTorus.basis_apply,
      ← Skein.QuantumTorus.basis_apply] at h'
    have e' := congrArg (fun a => Cluster.quiverForm (ClusterRealisation.discMatrix n) a
      (ClusterRealisation.pathExponent false i 1)) ((Skein.QuantumTorus.basis _ _).injective h')
    simp only [ClusterRealisation.form_exponentK_eq, ClusterRealisation.form_exponentK'_eq] at e'
    rw [ClusterRealisation.pathWeight_pathExponent false i (by omega),
      ClusterRealisation.pieceWeight, if_pos (by omega)] at e'
    simp [Pi.single_apply, CartanMatrix.A] at e'
  refine ⟨hc, fun h => hK (sub_eq_zero.1 ?_), fun h => hK (sub_eq_zero.1 ?_)⟩ <;>
  · rw [← chevalley_commutator hc i, h]
    simp

end QuantumGroup.BorelDouble.ChevalleySanity
