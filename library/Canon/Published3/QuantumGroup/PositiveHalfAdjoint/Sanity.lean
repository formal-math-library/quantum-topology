/-
Tests for the adjoint action on the positive half of a quantum group.
-/
import Canon.Published3.QuantumGroup.PositiveHalfAdjoint
import Canon.Published3.QuantumGroup.PositiveHalfDerivation.Sanity
import Canon.Published3.QuantumGroup.IteratedQCommutator
import Canon.Lemmas.Links3.QuantumGroup.PositiveHalf
import Canon.QuantumGroup.AntipodeCop
import Canon.Lemmas.Hopf.Adjoint

/-!
# Tests for the adjoint action on the positive half

* `ad (E_i)` is a twisted commutator with `θ_i` and a twisted derivation.  Its powers make the
  iterated `q`-commutators of the generators, and the quantum Serre relations say that the power
  `1 - a i j` kills `θ_j`.
* Under the embedding `θ_i ↦ E_i` into the quantum group it is the adjoint action of the Hopf
  algebra with `Δ (E_i) = E_i ⊗ 1 + K_i ⊗ E_i`.
* The algebra `V_X⁺` is generated in the quantum group by the orbits `ad (M_X) (E_j)` with `j ∉ X`.
  The skew derivations `r_i` with `i ∈ X` are zero on it, so that it does not contain `θ_i`; and
  with these `θ_i` it generates the positive half.
-/

noncomputable section

namespace Published3.QuantumGroup.PositiveHalfAdjointSanity

open _root_.QuantumGroup PositiveHalf PositiveHalfSymmetrySanity PositiveHalfDerivationSanity

variable {I Λ : Type*} [AddCommGroup Λ] {k : Type*} [Field k] (q : kˣ) {C : CartanDatum I}

/-! ### The adjoint action of a generator -/

/-- Conjugation by `K_i` on the positive half. -/
def conj (i : I) : PositiveHalf k q C ≃ₐ[k] PositiveHalf k q C :=
  torusAct k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)

theorem conj_theta (i j : I) :
    conj q i (theta k q C j) = ((q ^ C.pairing i j : kˣ) : k) • theta k q C j := by
  rw [conj, torusAct_theta, LatticeDatum.pairing_root]
  rfl

/-- Conjugation by `K_i` is the same for every lattice datum. -/
theorem torusAct_root (R : LatticeDatum C Λ) (i : I) (u : PositiveHalf k q C) :
    torusAct k q R (R.root i) u = conj q i u := by
  have h : (torusAct k q R (R.root i)).toAlgHom = (conj q i).toAlgHom :=
    hom_ext fun j => by
      change torusAct k q R _ _ = conj q i _
      rw [torusAct_theta, conj_theta, LatticeDatum.pairing_root]
      rfl
  exact DFunLike.congr_fun h u

theorem conj_comm (i j : I) (u : PositiveHalf k q C) :
    conj q i (conj q j u) = conj q j (conj q i u) := by
  rw [conj, conj, ← torusAct_add, ← torusAct_add, add_comm]

/-- Value: `ad (E_i) (u) = θ_i u - (K_i u K_i⁻¹) θ_i`. -/
theorem adTheta_apply (i : I) (u : PositiveHalf k q C) :
    adTheta k q C i u = theta k q C i * u - conj q i u * theta k q C i :=
  rfl

theorem conj_of_mem (i : I) {μ : I →₀ ℕ} {u : PositiveHalf k q C} (hu : u ∈ weightSpace k q C μ) :
    conj q i u = ((q ^ (μ.sum fun j n => n * C.pairing i j) : kˣ) : k) • u := by
  rw [conj, torusAct_of_mem q C _ _ hu]
  simp only [LatticeDatum.pairing_root]
  rfl

/-- Value: `ad (E_i) (u) = θ_i u - q ^ (α_i, μ) u θ_i` for `u` of weight `μ`. -/
theorem adTheta_of_mem (i : I) {μ : I →₀ ℕ} {u : PositiveHalf k q C}
    (hu : u ∈ weightSpace k q C μ) :
    adTheta k q C i u = theta k q C i * u -
      ((q ^ (μ.sum fun j n => n * C.pairing i j) : kˣ) : k) • (u * theta k q C i) := by
  rw [adTheta_apply, conj_of_mem q i hu, smul_mul_assoc]

/-- Value: `ad (E_i) (1) = 0`. -/
theorem adTheta_one (i : I) : adTheta k q C i 1 = 0 := by
  rw [adTheta_apply, map_one, mul_one, one_mul, sub_self]

/-- Property: `ad (E_i) (u v) = ad (E_i) (u) v + (K_i u K_i⁻¹) ad (E_i) (v)`. -/
theorem adTheta_mul (i : I) (u v : PositiveHalf k q C) :
    adTheta k q C i (u * v) = adTheta k q C i u * v + conj q i u * adTheta k q C i v := by
  rw [adTheta_apply, adTheta_apply, adTheta_apply, map_mul]
  noncomm_ring

/-- Link: the powers of `ad (E_i)` make the iterated `q`-commutators of the generators. -/
theorem adTheta_pow_theta (i j : I) (n : ℕ) :
    (adTheta k q C i ^ n : Module.End k _) (theta k q C j) =
      iteratedQCommutator ((q ^ C.pairing i i : kˣ) : k) ((q ^ C.pairing i j : kˣ) : k)
        (theta k q C i) (theta k q C j) n := by
  have hc : ∀ n, conj q i (iteratedQCommutator ((q ^ C.pairing i i : kˣ) : k)
      ((q ^ C.pairing i j : kˣ) : k) (theta k q C i) (theta k q C j) n) =
        (((q ^ C.pairing i j : kˣ) : k) * ((q ^ C.pairing i i : kˣ) : k) ^ n) •
          iteratedQCommutator ((q ^ C.pairing i i : kˣ) : k)
            ((q ^ C.pairing i j : kˣ) : k) (theta k q C i) (theta k q C j) n := by
    intro n
    induction n with
    | zero => simp [iteratedQCommutator, conj_theta]
    | succ n ih =>
      rw [iteratedQCommutator] at ih
      rw [iteratedQCommutator, qString_succ, map_sub, map_smul, map_mul, map_mul, ih, conj_theta]
      simp only [smul_mul_smul_comm, smul_sub, smul_smul]
      congr 2 <;> ring
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, ih, adTheta_apply, hc, smul_mul_assoc]
    rfl

/-- Property: the quantum Serre relations say that `ad (E_i)` to the power `1 - a i j` kills
`θ_j`. -/
theorem adTheta_pow_serre {i j : I} (hij : i ≠ j) :
    (adTheta k q C i ^ C.serreExp i j : Module.End k _) (theta k q C j) = 0 := by
  obtain ⟨m, hm, hm'⟩ := Uq.serreExp_eq (C := C) hij
  have h1 : q ^ C.pairing i j = (q ^ C.d i) ^ (1 - (C.serreExp i j : ℤ)) := by
    rw [hm, ← zpow_natCast, ← zpow_mul, CartanDatum.pairing]
    congr 2
    push_cast
    linarith
  have h2 : q ^ C.pairing i i = (q ^ C.d i) ^ (2 : ℤ) := by
    rw [← zpow_natCast, ← zpow_mul, CartanDatum.pairing, C.cartan_diag]
  rw [adTheta_pow_theta, ← qSerre_theta k q hij, qSerre_eq_twAd, h1, h2]
  rfl

/-- Value: `ad (E_i) (θ_i) = (1 - q_i²) θ_i²`. -/
theorem adTheta_theta_self (i : I) :
    adTheta k q C i (theta k q C i) =
      (1 - ((q ^ (2 * C.d i) : kˣ) : k)) • theta k q C i ^ 2 := by
  rw [adTheta_apply, conj_theta, CartanDatum.pairing, C.cartan_diag, smul_mul_assoc, sub_smul,
    one_smul, pow_two, mul_comm (C.d i : ℤ)]
  norm_cast

/-! ### The skew derivations and the adjoint action -/

/-- The Leibniz rule of `r_i`, with conjugation by `K_i` in place of the weight. -/
theorem derRight_mul_conj (i : I) (x y : PositiveHalf k q C) :
    derRight k q C i (x * y) = derRight k q C i x * conj q i y + x * derRight k q C i y := by
  refine DFunLike.congr_fun (LinearMap.ext_on_range (span_word q C)
    (f := derRight k q C i ∘ₗ LinearMap.mulLeft k x)
    (g := LinearMap.mulLeft k (derRight k q C i x) ∘ₗ (conj q i).toLinearMap +
      LinearMap.mulLeft k x ∘ₗ derRight k q C i) fun w => ?_) y
  change derRight k q C i (x * _) = derRight k q C i x * conj q i _ + x * derRight k q C i _
  rw [derRight_mul q C i x (word_mem_weightSpace q C w),
    conj_of_mem q i (word_mem_weightSpace q C w), mul_smul_comm]

/-- The Leibniz rule of `_i r`, with conjugation by `K_i` in place of the weight. -/
theorem der_mul_conj (i : I) (x y : PositiveHalf k q C) :
    der k q C i (x * y) = der k q C i x * y + conj q i x * der k q C i y := by
  refine DFunLike.congr_fun (LinearMap.ext_on_range (span_word q C)
    (f := der k q C i ∘ₗ LinearMap.mulRight k y)
    (g := LinearMap.mulRight k y ∘ₗ der k q C i +
      LinearMap.mulRight k (der k q C i y) ∘ₗ (conj q i).toLinearMap) fun w => ?_) x
  change der k q C i (_ * y) = der k q C i _ * y + conj q i _ * der k q C i y
  rw [der_mul q C i (word_mem_weightSpace q C w), conj_of_mem q i (word_mem_weightSpace q C w),
    smul_mul_assoc]

theorem pairing_comm (i j : I) : C.pairing i j = C.pairing j i :=
  C.symm i j

/-- `r_i` lowers the weight by `α_i`. -/
theorem derRight_conj (i j : I) (u : PositiveHalf k q C) :
    derRight k q C i (conj q j u) =
      ((q ^ C.pairing i j : kˣ) : k) • conj q j (derRight k q C i u) := by
  induction u using induction_left with
  | one => simp [derRight_one]
  | smul c u hu => rw [map_smul, map_smul, hu, map_smul, map_smul, smul_comm]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, smul_add]
  | theta_mul l u hu =>
    rw [map_mul, derRight_mul_conj, derRight_mul_conj, hu, conj_theta, map_smul, derRight_theta,
      map_add, map_mul, map_mul, conj_theta, conj_comm q i j]
    split_ifs with h
    · subst h
      rw [pairing_comm j l]
      simp [smul_smul]
    · simp [smul_smul]

/-- `_i r` lowers the weight by `α_i`. -/
theorem der_conj (i j : I) (u : PositiveHalf k q C) :
    der k q C i (conj q j u) = ((q ^ C.pairing i j : kˣ) : k) • conj q j (der k q C i u) := by
  induction u using induction_left with
  | one => simp [der_one]
  | smul c u hu => rw [map_smul, map_smul, hu, map_smul, map_smul, smul_comm]
  | add u v hu hv => rw [map_add, map_add, hu, hv, map_add, map_add, smul_add]
  | theta_mul l u hu =>
    rw [map_mul, der_mul_conj, der_mul_conj, hu, conj_theta, map_smul, map_smul, der_theta,
      map_add, map_mul, map_mul, conj_theta, map_smul, conj_theta]
    split_ifs with h
    · subst h
      rw [pairing_comm j l]
      simp [smul_smul, mul_comm]
    · simp [smul_smul, mul_comm]

/-- Property: `ad (E_j)` preserves the kernel of `r_i`. -/
theorem derRight_adTheta {i : I} (j : I) {u : PositiveHalf k q C} (hu : derRight k q C i u = 0) :
    derRight k q C i (adTheta k q C j u) = 0 := by
  rw [adTheta_apply, map_sub, derRight_mul_conj, derRight_mul_conj, derRight_conj, hu,
    derRight_theta]
  split_ifs with h
  · subst h
    simp
  · simp

open Classical in
/-- Property: `_i r ∘ ad (E_j) = q ^ (α_i, α_j) ad (E_j) ∘ _i r` up to a multiple of the identity on
every weight space. -/
theorem der_adTheta (i j : I) (u : PositiveHalf k q C) :
    der k q C i (adTheta k q C j u) = (if j = i then u - conj q i (conj q i u) else 0) +
      ((q ^ C.pairing i j : kˣ) : k) • adTheta k q C j (der k q C i u) := by
  rw [adTheta_apply, adTheta_apply, map_sub, der_mul_conj, der_mul_conj, der_conj, der_theta,
    conj_theta]
  split_ifs with h
  · subst h
    simp [smul_sub]
    abel
  · simp [smul_sub]

/-! ### The subalgebra `V_X⁺` -/

theorem torusAct_adTheta (R : LatticeDatum C Λ) (μ : Λ) (i : I) (u : PositiveHalf k q C) :
    torusAct k q R μ (adTheta k q C i u) =
      ((q ^ R.pairing i μ : kˣ) : k) • adTheta k q C i (torusAct k q R μ u) := by
  rw [adTheta_apply, adTheta_apply, map_sub, map_mul, map_mul, torusAct_theta, ← torusAct_root q R,
    ← torusAct_root q R, ← torusAct_add, ← torusAct_add, add_comm, smul_sub, smul_mul_assoc,
    mul_smul_comm]

/-- The space spanned by the elements that the `ad (E_i)` with `i ∈ X` make of `θ_j`. -/
def orbit (C : CartanDatum I) (X : Set I) (j : I) : Submodule k (PositiveHalf k q C) :=
  Submodule.span k {x | ∃ w : List I, (∀ i ∈ w, i ∈ X) ∧
    x = w.foldr (fun i => adTheta k q C i) (theta k q C j)}

variable {X : Set I} {j : I}

theorem theta_mem_orbit : theta k q C j ∈ orbit q C X j :=
  Submodule.subset_span ⟨[], by simp, rfl⟩

theorem adTheta_mem_orbit {i : I} (hi : i ∈ X) {u : PositiveHalf k q C} (hu : u ∈ orbit q C X j) :
    adTheta k q C i u ∈ orbit q C X j := by
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨w, hw, rfl⟩ := hu
    exact Submodule.subset_span ⟨i :: w, by simpa [hi] using hw, rfl⟩
  | zero => simp
  | add u v _ _ hu hv => exact map_add (adTheta k q C i) u v ▸ add_mem hu hv
  | smul c u _ hu => exact map_smul (adTheta k q C i) c u ▸ Submodule.smul_mem _ c hu

/-- An induction principle: a subspace that contains `θ_j` and is stable under the `ad (E_i)` with
`i ∈ X` contains the orbit of `θ_j`. -/
theorem orbit_le {S : Submodule k (PositiveHalf k q C)} (h0 : theta k q C j ∈ S)
    (h : ∀ i ∈ X, ∀ u ∈ orbit q C X j, u ∈ S → adTheta k q C i u ∈ S) : orbit q C X j ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨w, hw, rfl⟩
  induction w with
  | nil => exact h0
  | cons i w ih =>
    exact h i (hw i (by simp)) _ (Submodule.subset_span ⟨w, fun l hl => hw l (by simp [hl]), rfl⟩)
      (ih fun l hl => hw l (by simp [hl]))

theorem torusAct_mem_orbit (R : LatticeDatum C Λ) (μ : Λ) {u : PositiveHalf k q C}
    (hu : u ∈ orbit q C X j) : torusAct k q R μ u ∈ orbit q C X j := by
  refine orbit_le q (S := (orbit q C X j).comap (torusAct k q R μ).toLinearMap) ?_ ?_ hu
  · change torusAct k q R μ (theta k q C j) ∈ orbit q C X j
    rw [torusAct_theta]
    exact Submodule.smul_mem _ _ (theta_mem_orbit q)
  · intro i hi u _ hu
    change torusAct k q R μ (adTheta k q C i u) ∈ orbit q C X j
    rw [torusAct_adTheta]
    exact Submodule.smul_mem _ _ (adTheta_mem_orbit q hi hu)

theorem derRight_orbit {i : I} (hij : j ≠ i) {u : PositiveHalf k q C} (hu : u ∈ orbit q C X j) :
    derRight k q C i u = 0 :=
  orbit_le q (S := LinearMap.ker (derRight k q C i))
    ((derRight_theta q C i j).trans (if_neg hij)) (fun l _ _ _ => derRight_adTheta q l) hu

theorem der_mem_orbit {i : I} (hij : j ≠ i) {u : PositiveHalf k q C} (hu : u ∈ orbit q C X j) :
    der k q C i u ∈ orbit q C X j := by
  refine orbit_le q (S := (orbit q C X j).comap (der k q C i)) ?_ ?_ hu
  · change der k q C i (theta k q C j) ∈ orbit q C X j
    rw [der_theta, if_neg hij]
    exact zero_mem _
  · intro l hl u hu0 hu
    change der k q C i (adTheta k q C l u) ∈ orbit q C X j
    rw [der_adTheta]
    refine add_mem ?_ (Submodule.smul_mem _ _ (adTheta_mem_orbit q hl hu))
    split_ifs
    · exact sub_mem hu0 (torusAct_mem_orbit q _ _ (torusAct_mem_orbit q _ _ hu0))
    · exact zero_mem _

/-- Link: for `X = {i}` the algebra is generated by the `ad (E_i) ^ n (θ_j)` with `j ≠ i`. -/
theorem adSubalgebra_singleton (i : I) :
    adSubalgebra k q C {i} = Algebra.adjoin k {x | ∃ (j : I) (n : ℕ), j ≠ i ∧
      x = (adTheta k q C i ^ n : Module.End k _) (theta k q C j)} := by
  have h : ∀ (n : ℕ) (x : PositiveHalf k q C), (List.replicate n i).foldr
      (fun i => adTheta k q C i) x = (adTheta k q C i ^ n : Module.End k _) x := fun n x => by
    induction n with
    | zero => rfl
    | succ n ih => rw [List.replicate_succ, List.foldr_cons, ih, pow_succ', Module.End.mul_apply]
  rw [adSubalgebra]
  congr 1
  ext x
  constructor
  · rintro ⟨w, j, hw, hj, rfl⟩
    rw [List.eq_replicate_of_mem hw, h]
    exact ⟨j, _, hj, rfl⟩
  · rintro ⟨j, n, hj, rfl⟩
    exact ⟨List.replicate n i, j, fun l hl => List.eq_of_mem_replicate hl, hj, (h n _).symm⟩

/-- Example: `V_X⁺` contains the `θ_j` with `j ∉ X`. -/
theorem theta_mem_adSubalgebra (hj : j ∉ X) : theta k q C j ∈ adSubalgebra k q C X :=
  Algebra.subset_adjoin ⟨[], j, by simp, hj, rfl⟩

theorem orbit_le_adSubalgebra (hj : j ∉ X) :
    orbit q C X j ≤ (adSubalgebra k q C X).toSubmodule :=
  Submodule.span_le.mpr fun _ ⟨w, hw, hx⟩ => Algebra.subset_adjoin ⟨w, j, hw, hj, hx⟩

theorem torusAct_mem_adSubalgebra (R : LatticeDatum C Λ) (μ : Λ) {x : PositiveHalf k q C}
    (hx : x ∈ adSubalgebra k q C X) : torusAct k q R μ x ∈ adSubalgebra k q C X := by
  refine Algebra.adjoin_le (S := (adSubalgebra k q C X).comap (torusAct k q R μ).toAlgHom) ?_ hx
  rintro _ ⟨w, j, hw, hj, rfl⟩
  exact orbit_le_adSubalgebra q hj
    (torusAct_mem_orbit q R μ (Submodule.subset_span ⟨w, hw, rfl⟩))

/-- Property: `V_X⁺` is stable under `ad (E_i)` for `i ∈ X`. -/
theorem adTheta_mem_adSubalgebra {i : I} (hi : i ∈ X) {x : PositiveHalf k q C}
    (hx : x ∈ adSubalgebra k q C X) : adTheta k q C i x ∈ adSubalgebra k q C X := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, j, hw, hj, rfl⟩ := hx
    exact orbit_le_adSubalgebra q hj
      (adTheta_mem_orbit q hi (Submodule.subset_span ⟨w, hw, rfl⟩))
  | algebraMap c =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, adTheta_one, smul_zero]
    exact zero_mem _
  | add x y _ _ hx hy => exact map_add (adTheta k q C i) x y ▸ add_mem hx hy
  | mul x y hx hy hx' hy' =>
    rw [adTheta_mul]
    exact add_mem (mul_mem hx' hy) (mul_mem (torusAct_mem_adSubalgebra q _ _ hx) hy')

/-- Property: the skew derivations `r_i` with `i ∈ X` are zero on `V_X⁺`. -/
theorem derRight_of_mem_adSubalgebra {i : I} (hi : i ∈ X) {x : PositiveHalf k q C}
    (hx : x ∈ adSubalgebra k q C X) : derRight k q C i x = 0 := by
  induction hx using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨w, j, hw, hj, rfl⟩ := hx
    exact derRight_orbit q (X := X) (fun h : j = i => hj (h ▸ hi))
      (Submodule.subset_span ⟨w, hw, rfl⟩)
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, derRight_one, smul_zero]
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [derRight_mul_conj, hx, hy, zero_mul, mul_zero, add_zero]

/-- Non-example: `V_X⁺` does not contain the `θ_i` with `i ∈ X`. -/
theorem theta_notMem_adSubalgebra {i : I} (hi : i ∈ X) : theta k q C i ∉ adSubalgebra k q C X := by
  intro h
  have h1 := derRight_of_mem_adSubalgebra q hi h
  rw [derRight_theta, if_pos rfl] at h1
  have h2 := congrArg (lift k q C (fun _ => (0 : k)) fun i j hij => by
    obtain ⟨m, hm, -⟩ := Uq.serreExp_eq (C := C) hij
    rw [hm, qSerre_zero_left _ (Nat.succ_ne_zero m)]) h1
  rw [map_one, map_zero] at h2
  exact one_ne_zero h2

/-- Value: `V_∅⁺` is the whole positive half. -/
theorem adSubalgebra_empty : adSubalgebra k q C ∅ = ⊤ := by
  refine top_unique (adjoin_range_theta.ge.trans (Algebra.adjoin_le ?_))
  rintro _ ⟨j, rfl⟩
  exact theta_mem_adSubalgebra q (Set.notMem_empty j)

/-- Value: if `X` is the set of all indices, `V_X⁺` consists of the scalars. -/
theorem adSubalgebra_univ : adSubalgebra k q C Set.univ = ⊥ := by
  refine bot_unique (Algebra.adjoin_le ?_)
  rintro _ ⟨w, j, hw, hj, rfl⟩
  exact (hj (Set.mem_univ j)).elim

/-- Property: every element of the positive half is a sum of products of elements of `V_X⁺` and of
the subalgebra generated by the `θ_i` with `i ∈ X`. -/
theorem adSubalgebra_mul_adjoin :
    (adSubalgebra k q C X).toSubmodule * (Algebra.adjoin k (theta k q C '' X)).toSubmodule = ⊤ := by
  refine Submodule.eq_top_iff'.mpr fun x => ?_
  induction x using induction_left with
  | one =>
    exact mul_one (1 : PositiveHalf k q C) ▸
      Submodule.mul_mem_mul (Subalgebra.one_mem _) (Subalgebra.one_mem _)
  | smul c x hx => exact Submodule.smul_mem _ c hx
  | add x y hx hy => exact add_mem hx hy
  | theta_mul i x hx =>
    induction hx using Submodule.mul_induction_on' with
    | mem_mul_mem v hv m hm =>
      by_cases hi : i ∈ X
      · have h : theta k q C i * (v * m) =
            adTheta k q C i v * m + conj q i v * (theta k q C i * m) := by
          rw [adTheta_apply]
          noncomm_ring
        exact h ▸ add_mem (Submodule.mul_mem_mul (adTheta_mem_adSubalgebra q hi hv) hm)
          (Submodule.mul_mem_mul (torusAct_mem_adSubalgebra q _ _ hv)
            (Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨i, hi, rfl⟩) hm))
      · exact mul_assoc (theta k q C i) v m ▸
          Submodule.mul_mem_mul (Subalgebra.mul_mem _ (theta_mem_adSubalgebra q hi) hv) hm
    | add x _ y _ hx hy => exact mul_add (theta k q C i) x y ▸ add_mem hx hy

/-! ### The adjoint action of the quantum group -/

/-- The Hopf algebra structure on the quantum group with `Δ (E_i) = E_i ⊗ 1 + K_i ⊗ E_i`. -/
@[reducible]
def hopfCop (R : LatticeDatum C Λ) : HopfAlgebra k (Uq k q R) :=
  { Uq.bialgebraCop k q R with
    antipode := Uq.antipodeCop k q R
    mul_antipode_rTensor_comul := LinearMap.ext fun a =>
      ((Uq.uniqueAntipodeCop k q R).default.2.2.2.2.2.2 a).1
    mul_antipode_lTensor_comul := LinearMap.ext fun a =>
      ((Uq.uniqueAntipodeCop k q R).default.2.2.2.2.2.2 a).2 }

/-- The adjoint action `ad (x) (u) = ∑ x₁ u S (x₂)` of the quantum group on itself. -/
def ad (R : LatticeDatum C Λ) : Uq k q R →ₗ[k] Uq k q R →ₗ[k] Uq k q R :=
  letI := hopfCop q R
  Hopf.adjoint k

variable (R : LatticeDatum C Λ)

theorem ad_mul (x y u : Uq k q R) : ad q R (x * y) u = ad q R x (ad q R y u) :=
  let := hopfCop q R
  Hopf.adjoint_mul_left x y u

theorem ad_algebraMap (c : k) (u : Uq k q R) : ad q R (algebraMap k _ c) u = c • u := by
  let := hopfCop q R
  rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply]
  exact congrArg (c • ·) (Hopf.adjoint_one_left u)

theorem ad_E (i : I) (u : Uq k q R) :
    ad q R (Uq.E k q R i) u = Uq.E k q R i * u -
      Uq.K k q R (R.root i) * u * Uq.K k q R (-R.root i) * Uq.E k q R i := by
  let := hopfCop q R
  have h : Coalgebra.comul (R := k) (Uq.E k q R i) =
      Uq.E k q R i ⊗ₜ[k] (1 : Uq k q R) + Uq.K k q R (R.root i) ⊗ₜ[k] Uq.E k q R i :=
    Uq.lift_E ..
  have h1 : HopfAlgebra.antipode k (Uq.E k q R i) = -(Uq.K k q R (-R.root i) * Uq.E k q R i) :=
    (Uq.uniqueAntipodeCop k q R).default.2.2.2.1 i
  change Hopf.adjoint k _ u = _
  rw [Hopf.adjoint_apply, h, map_add, Hopf.adjointAux_tmul, Hopf.adjointAux_tmul, h1,
    HopfAlgebra.antipode_one, mul_one, mul_neg, ← sub_eq_add_neg, mul_assoc, mul_assoc, mul_assoc]

theorem ad_F (i : I) (u : Uq k q R) :
    ad q R (Uq.F k q R i) u =
      (Uq.F k q R i * u - u * Uq.F k q R i) * Uq.K k q R (R.root i) := by
  let := hopfCop q R
  have h : Coalgebra.comul (R := k) (Uq.F k q R i) =
      Uq.F k q R i ⊗ₜ[k] Uq.K k q R (-R.root i) + (1 : Uq k q R) ⊗ₜ[k] Uq.F k q R i :=
    Uq.lift_F ..
  have h1 : HopfAlgebra.antipode k (Uq.F k q R i) = -(Uq.F k q R i * Uq.K k q R (R.root i)) :=
    (Uq.uniqueAntipodeCop k q R).default.2.2.2.2.1 i
  have h2 : HopfAlgebra.antipode k (Uq.K k q R (-R.root i)) = Uq.K k q R (- -R.root i) :=
    (Uq.uniqueAntipodeCop k q R).default.2.2.2.2.2.1 _
  change Hopf.adjoint k _ u = _
  rw [Hopf.adjoint_apply, h, map_add, Hopf.adjointAux_tmul, Hopf.adjointAux_tmul, h1, h2, neg_neg]
  noncomm_ring

theorem ad_K (μ : Λ) (u : Uq k q R) :
    ad q R (Uq.K k q R μ) u = Uq.K k q R μ * u * Uq.K k q R (-μ) := by
  let := hopfCop q R
  have h : Coalgebra.comul (R := k) (Uq.K k q R μ) = Uq.K k q R μ ⊗ₜ[k] Uq.K k q R μ :=
    Uq.lift_K ..
  have h1 : HopfAlgebra.antipode k (Uq.K k q R μ) = Uq.K k q R (-μ) :=
    (Uq.uniqueAntipodeCop k q R).default.2.2.2.2.2.1 _
  change Hopf.adjoint k _ u = _
  rw [Hopf.adjoint_apply, h, Hopf.adjointAux_tmul, h1]

/-- The embedding `θ_i ↦ E_i` of the positive half into the quantum group. -/
def toUq : PositiveHalf k q C →ₐ[k] Uq k q R :=
  Uq.serreToE k q R

theorem toUq_theta (i : I) : toUq q R (theta k q C i) = Uq.E k q R i :=
  Uq.serreToE_serreGen k q R i

/-- Link: on the positive half `ad (E_i)` is the adjoint action of `E_i` on the quantum group, for
the coproduct `Δ (E_i) = E_i ⊗ 1 + K_i ⊗ E_i`. -/
theorem toUq_adTheta (i : I) (u : PositiveHalf k q C) :
    toUq q R (adTheta k q C i u) = ad q R (Uq.E k q R i) (toUq q R u) := by
  rw [ad_E, adTheta_apply, map_sub, map_mul, map_mul, toUq_theta, ← torusAct_root q R]
  exact congrArg (fun x => _ - x * Uq.E k q R i) (serreToE_torusAct q R (R.root i) u)

/-- The subalgebra `M_X` of the quantum group generated by the `E_i`, `F_i` and `K_i ^ (± 1)` with
`i ∈ X`. -/
def levi (X : Set I) : Subalgebra k (Uq k q R) :=
  Algebra.adjoin k {x | ∃ i ∈ X, x = Uq.E k q R i ∨ x = Uq.F k q R i ∨ x = Uq.K k q R (R.root i) ∨
    x = Uq.K k q R (-R.root i)}

/-- Property: for `j ∉ X` the adjoint action of `M_X` preserves the image of the orbit of `θ_j`. -/
theorem ad_mem_map_orbit (hj : j ∉ X) {m : Uq k q R} (hm : m ∈ levi q R X) {x : Uq k q R}
    (hx : x ∈ (orbit q C X j).map (toUq q R).toLinearMap) :
    ad q R m x ∈ (orbit q C X j).map (toUq q R).toLinearMap := by
  induction hm using Algebra.adjoin_induction generalizing x with
  | mem m hm =>
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨i, hi, rfl | rfl | rfl | rfl⟩ := hm
    · exact ⟨_, adTheta_mem_orbit q hi hu, toUq_adTheta q R i u⟩
    · have hij : j ≠ i := fun h => hj (h ▸ hi)
      have h : toUq q R u * Uq.F k q R i - Uq.F k q R i * toUq q R u =
          (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹ •
            (toUq q R (derRight k q C i u) * Uq.K k q R (R.root i) -
              Uq.K k q R (-R.root i) * toUq q R (der k q C i u)) :=
        serreToE_commutator q C R i u
      rw [derRight_orbit q hij hu] at h
      refine ⟨_, Submodule.smul_mem _ (((q ^ C.d i : kˣ) : k) - ((q ^ C.d i)⁻¹ : kˣ))⁻¹
        (torusAct_mem_orbit q R (-R.root i) (der_mem_orbit q hij hu)), ?_⟩
      change toUq q R (_ • _) = ad q R _ (toUq q R u)
      rw [ad_F, ← neg_sub (toUq q R u * _), h, map_smul, map_zero, zero_mul, zero_sub, smul_neg,
        neg_neg, smul_mul_assoc]
      exact congrArg (_ • ·) ((serreToE_torusAct q R _ _).trans (by rw [neg_neg]; rfl))
    · exact ⟨_, torusAct_mem_orbit q R (R.root i) hu,
        (serreToE_torusAct q R _ u).trans (ad_K q R _ _).symm⟩
    · exact ⟨_, torusAct_mem_orbit q R (-R.root i) hu,
        (serreToE_torusAct q R _ u).trans (ad_K q R _ _).symm⟩
  | algebraMap c => exact ad_algebraMap q R c x ▸ Submodule.smul_mem _ c hx
  | add m n _ _ hm hn =>
    rw [map_add, LinearMap.add_apply]
    exact add_mem (hm hx) (hn hx)
  | mul m n _ _ hm hn => exact ad_mul q R m n x ▸ hm (hn hx)

/-- Link: in the quantum group `V_X⁺` is the subalgebra generated by the orbits `ad (M_X) (E_j)`
with `j ∉ X`. -/
theorem map_adSubalgebra :
    (adSubalgebra k q C X).map (toUq q R) =
      Algebra.adjoin k {x | ∃ j ∉ X, ∃ m ∈ levi q R X, x = ad q R m (Uq.E k q R j)} := by
  rw [adSubalgebra, AlgHom.map_adjoin]
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨_, ⟨w, j, hw, hj, rfl⟩, rfl⟩
    refine ⟨j, hj, (w.map (Uq.E k q R)).prod, list_prod_mem fun x hx => ?_, ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
      exact Algebra.subset_adjoin ⟨i, hw i hi, Or.inl rfl⟩
    · induction w with
      | nil =>
        rw [List.map_nil, List.prod_nil, ← map_one (algebraMap k _), ad_algebraMap, one_smul]
        exact toUq_theta q R j
      | cons i w ih =>
        rw [List.map_cons, List.prod_cons, ad_mul, ← ih fun l hl => hw l (by simp [hl])]
        exact toUq_adTheta q R i _
  · rintro _ ⟨j, hj, m, hm, rfl⟩
    have h := ad_mem_map_orbit q R hj hm
      (x := Uq.E k q R j) ⟨_, theta_mem_orbit q, toUq_theta q R j⟩
    obtain ⟨u, hu, h⟩ := h
    rw [← h, ← AlgHom.map_adjoin]
    refine ⟨u, ?_, rfl⟩
    exact orbit_le_adSubalgebra q hj hu

/-! ### Type `A₂` -/

theorem typeA_two_mul_ne_zero : theta k q (CartanDatum.typeA 2) 1 * theta k q _ 0 ≠ 0 := by
  intro h
  have h1 := unop_sigma_mul q (theta k q (CartanDatum.typeA 2) 1) (theta k q _ 0)
  rw [h, map_zero, MulOpposite.unop_zero, unop_sigma_theta, unop_sigma_theta] at h1
  exact typeA_two_mul_ne q (h1.symm.trans h.symm)

/-- Example: in type `A₂` at `q = 2` the element `ad (E_0) (θ_1)` is `θ_0 θ_1 - 1/2 θ_1 θ_0`, and
not the commutator of `θ_0` and `θ_1`; and `ad (E_0)` sends it to `0`. -/
theorem typeA_two_adTheta :
    adTheta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) 0 (theta _ _ _ 1) =
        theta _ _ _ 0 * theta _ _ _ 1 - (1 / 2 : ℚ) • (theta _ _ _ 1 * theta _ _ _ 0) ∧
      adTheta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) 0 (theta _ _ _ 1) ≠
        theta _ _ _ 0 * theta _ _ _ 1 - theta _ _ _ 1 * theta _ _ _ 0 ∧
      adTheta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) 0
        (adTheta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) 0 (theta _ _ _ 1)) = 0 := by
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have he : (CartanDatum.typeA 2).serreExp 0 1 = 2 := by decide
  have h : adTheta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) 0 (theta _ _ _ 1) =
      theta _ _ _ 0 * theta _ _ _ 1 - (1 / 2 : ℚ) • (theta _ _ _ 1 * theta _ _ _ 0) := by
    rw [adTheta_apply, conj_theta, hp, smul_mul_assoc]
    norm_num
  refine ⟨h, fun h' => typeA_two_mul_ne_zero (Units.mk0 (2 : ℚ) two_ne_zero) ?_, ?_⟩
  · have h1 := sub_right_injective (h.symm.trans h')
    have h2 : (1 / 2 : ℚ) • (theta ℚ (Units.mk0 2 two_ne_zero) (CartanDatum.typeA 2) 1 *
        theta _ _ _ 0) = 0 := by
      have h3 : (1 / 2 : ℚ) = 1 - 1 / 2 := by norm_num
      rw [h3, sub_smul, one_smul, h1, sub_self]
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
  · have h1 := adTheta_pow_serre (k := ℚ) (Units.mk0 2 two_ne_zero)
      (C := CartanDatum.typeA 2) (i := 0) (j := 1) (by decide)
    rwa [he, pow_two, Module.End.mul_apply] at h1

end Published3.QuantumGroup.PositiveHalfAdjointSanity

end
