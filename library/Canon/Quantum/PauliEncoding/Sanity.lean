import Canon.Quantum.CliffordHierarchy.Sanity
import Canon.Quantum.PauliEncoding
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for encodings of stabilizer codes

The repetition code of two qubits, with the stabilizer `σᶻ σᶻ`, is encoded by `|z⟩ ↦ |z z⟩`:
the encoded Pauli operators are exactly the restrictions of the Pauli operators that commute with
the stabilizer. The same code space with a rephased basis `|z⟩ ↦ ω ^ z |z z⟩` is not an encoding,
and neither is an isometry onto another subspace or into a proper part of a code space.
-/

namespace Quantum

namespace PauliEncodingTest

open CliffordTest (clm_ext_single pauli pauli_mem pauli_single omega omega_sq pauliGroup_mul_self
  smul_unitary_injective)
open LocalOperatorTest (supportedOn_iff_commute supportedOn_empty_iff)

/-- The stabilizer `σᶻ σᶻ` of the repetition code. -/
noncomputable def zz : unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) :=
  pauli 0 1

/-- The stabilizer group of the repetition code. -/
noncomputable def repetition : Subgroup (unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))) :=
  Subgroup.zpowers zz

/-- The operator of the stabilizer `σᶻ σᶻ` is a `z`-string. -/
theorem coe_zz : (zz : QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) = pauliZString 1 := by
  simp [zz, pauli, pauliXString_zero]

/-- The stabilizer `σᶻ σᶻ` is an involution. -/
theorem zz_mul_self : zz * zz = 1 :=
  Subtype.ext (by rw [Submonoid.coe_mul, coe_zz, pauliZString_mul_self, OneMemClass.coe_one])

/-- The elements of the stabilizer group are `1` and `σᶻ σᶻ`. -/
theorem mem_repetition_iff (s : unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))) :
    s ∈ repetition ↔ s = 1 ∨ s = zz := by
  refine ⟨fun h => ?_, fun h => h.elim (fun e => e ▸ repetition.one_mem)
    fun e => e ▸ Subgroup.mem_zpowers zz⟩
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp h
  have h2 : zz ^ (2 : ℤ) = 1 := by rw [zpow_two, zz_mul_self]
  rcases Int.even_or_odd' n with ⟨k, rfl | rfl⟩
  · left; rw [zpow_mul, h2, one_zpow]
  · right; rw [zpow_add, zpow_mul, h2, one_zpow, one_mul, zpow_one]

/-- The repetition code is a stabilizer code. -/
theorem isStabilizerGroup_repetition : IsStabilizerGroup repetition := by
  refine ⟨Subgroup.zpowers_le.mpr (pauli_mem 0 1), fun s hs t ht => ?_, fun h => ?_⟩
  · rcases (mem_repetition_iff s).mp hs with rfl | rfl <;>
      rcases (mem_repetition_iff t).mp ht with rfl | rfl <;>
      first | exact Commute.one_left _ | exact Commute.one_right _ | exact Commute.refl _
  · rcases (mem_repetition_iff _).mp h with h | h
    · have := congrArg (fun s : unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) =>
        ((s : QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) (EuclideanSpace.single 0 1)).ofLp 0) h
      norm_num [Unitary.coe_neg] at this
    · have := congrArg (fun s : unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) =>
        ((s : QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) (EuclideanSpace.single 0 1)).ofLp 0) h
      norm_num [Unitary.coe_neg, coe_zz, pauliZString_apply] at this

/-- The code space of the repetition code: the vectors that vanish off the strings `00`, `11`. -/
theorem mem_codeSpace_iff (ψ : QubitSpace (Fin 2)) :
    ψ ∈ stabilizerCodeSpace repetition ↔ ∀ x, x 0 ≠ x 1 → ψ.ofLp x = 0 := by
  have hdot : ∀ x : Fin 2 → ZMod 2, (1 : Fin 2 → ZMod 2) ⬝ᵥ x ≠ 0 ↔ x 0 ≠ x 1 := by decide
  simp only [stabilizerCodeSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul,
    ContinuousLinearMap.coe_coe]
  constructor
  · intro h x hx
    have := h zz (Subgroup.mem_zpowers zz)
    rw [coe_zz, pauliZString_apply_eq_self_iff] at this
    exact this x ((hdot x).mpr hx)
  · intro h s hs
    rcases (mem_repetition_iff s).mp hs with rfl | rfl
    · rfl
    · rw [coe_zz, pauliZString_apply_eq_self_iff]
      exact fun x hx => h x ((hdot x).mp hx)

/-- The images `φ z |z z⟩` of the basis vectors under a phase function `φ`. -/
noncomputable def vec (φ : ZMod 2 → Circle) (z : Fin 1 → ZMod 2) : QubitSpace (Fin 2) :=
  (φ (z 0) : ℂ) • EuclideanSpace.single (fun _ => z 0) 1

/-- The images of the basis vectors are orthonormal. -/
theorem orthonormal_vec (φ : ZMod 2 → Circle) : Orthonormal ℂ (vec φ) := by
  rw [orthonormal_iff_ite]
  intro i j
  have hinj : (fun _ : Fin 2 => i 0) = (fun _ => j 0) ↔ i = j :=
    ⟨fun h => funext fun k => by rw [Subsingleton.elim k 0]; exact congrFun h 0, fun h => by rw [h]⟩
  by_cases h : i = j
  · subst h
    simp [vec, norm_smul, Circle.norm_coe]
  · have : (fun _ : Fin 2 => i 0) ≠ fun _ => j 0 := fun he => h (hinj.mp he)
    simp [vec, inner_smul_left, inner_smul_right, EuclideanSpace.inner_single_left,
      this, h]

/-- The linear map that sends `|z⟩` to `φ z |z z⟩`. -/
noncomputable def rephased (φ : ZMod 2 → Circle) :
    QubitSpace (Fin 1) →ₗᵢ[ℂ] QubitSpace (Fin 2) :=
  ((EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis.constr ℂ (vec φ)).isometryOfOrthonormal
    (v := (EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis)
    (OrthonormalBasis.coe_toBasis (EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ) ▸
      (EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).orthonormal)
    (by
      have : ((EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis.constr ℂ (vec φ)) ∘
          (EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis = vec φ :=
        funext fun i => Module.Basis.constr_basis _ _ _ i
      rw [this]
      exact orthonormal_vec φ)

/-- The value of the encoding on a basis vector. -/
theorem rephased_single (φ : ZMod 2 → Circle) (z : Fin 1 → ZMod 2) :
    rephased φ (EuclideanSpace.single z 1) = vec φ z := by
  show (EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis.constr ℂ (vec φ)
    (EuclideanSpace.single z 1) = vec φ z
  rw [← EuclideanSpace.basisFun_apply, ← OrthonormalBasis.coe_toBasis, Module.Basis.constr_basis]

/-- The image of `|z⟩ ↦ φ z |z z⟩` is the code space. -/
theorem range_rephased (φ : ZMod 2 → Circle) :
    (rephased φ).toLinearMap.range = stabilizerCodeSpace repetition := by
  have hr : (rephased φ).toLinearMap.range = Submodule.span ℂ (Set.range (vec φ)) := by
    show ((EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis.constr ℂ (vec φ)).range = _
    rw [Module.Basis.constr_range]
  rw [hr]
  refine le_antisymm (Submodule.span_le.mpr ?_) fun ψ hψ => ?_
  · rintro _ ⟨z, rfl⟩
    refine (mem_codeSpace_iff _).mpr fun x hx => ?_
    simp [vec, show x ≠ fun _ => z 0 from fun h => hx (by simp [h])]
  · rw [mem_codeSpace_iff] at hψ
    rw [← (EuclideanSpace.basisFun (Fin 2 → ZMod 2) ℂ).toBasis.sum_repr ψ]
    refine Submodule.sum_mem _ fun x _ => ?_
    by_cases hx : x 0 = x 1
    · have hxe : (fun _ : Fin 2 => x 0) = x := funext fun k => by fin_cases k <;> simp [hx]
      have hv : vec φ (fun _ => x 0) = (φ (x 0) : ℂ) • EuclideanSpace.single x 1 := by
        rw [vec, hxe]
      have h : EuclideanSpace.single x (1 : ℂ) = (φ (x 0) : ℂ)⁻¹ • vec φ (fun _ => x 0) := by
        rw [hv, inv_smul_smul₀ (by simp)]
      simp only [OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.coe_toBasis,
        EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr]
      rw [h, smul_smul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
    · simp [hψ x hx]

/-- Two linear maps on one qubit that agree on the two basis vectors are equal. -/
theorem eq_of_single {A B : QubitSpace (Fin 1) →ₗ[ℂ] QubitSpace (Fin 2)}
    (h : ∀ z, A (EuclideanSpace.single z 1) = B (EuclideanSpace.single z 1)) (ψ) : A ψ = B ψ := by
  have : A = B := (EuclideanSpace.basisFun (Fin 1 → ZMod 2) ℂ).toBasis.ext (by simpa using h)
  rw [this]

/-- The repetition encoding carries `i^n X(a) Z(b)` to `i^n X(a a) Z(b 0)`. -/
theorem rephased_one_intertwines (n : ℕ) (c d : Fin 2 → ZMod 2) (a b : Fin 1 → ZMod 2)
    (hc : ∀ k, c k = a 0) (hd : d 0 + d 1 = b 0) (ψ : QubitSpace (Fin 1)) :
    (Complex.I ^ n • (pauliXString c * pauliZString d)) (rephased 1 ψ) =
      rephased 1 ((Complex.I ^ n • (pauliXString a * pauliZString b)) ψ) := by
  refine eq_of_single (A := ((Complex.I ^ n • (pauliXString c * pauliZString d)) :
    QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)).toLinearMap ∘ₗ (rephased 1).toLinearMap)
    (B := (rephased 1).toLinearMap ∘ₗ ((Complex.I ^ n • (pauliXString a * pauliZString b)) :
    QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)).toLinearMap) (fun z => ?_) ψ
  have hp : ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (u v y : κ → ZMod 2),
      (pauliXString u * pauliZString v) (EuclideanSpace.single y 1) =
        bitSign (v ⬝ᵥ y) • EuclideanSpace.single (y + u) 1 := fun κ _ _ u v y => pauli_single u v y
  have hdot : d ⬝ᵥ (fun _ => z 0) = b ⬝ᵥ z := by
    simp [dotProduct, Fin.sum_univ_two, ← add_mul, hd]
  have hadd : ((fun _ => z 0) + c : Fin 2 → ZMod 2) = fun _ => z 0 + a 0 :=
    funext fun k => by simp [hc]
  simp only [LinearMap.comp_apply, LinearIsometry.coe_toLinearMap, ContinuousLinearMap.coe_coe,
    smul_apply, hp, rephased_single, vec, Pi.one_apply, Circle.coe_one, one_smul, map_smul, hdot,
    hadd, Pi.add_apply]

/-- Rephasing `|1 1⟩` by `e^{πi/4}` keeps the code space and loses the encoding: the image is
right, and the flip of the encoded qubit is no physical Pauli operator. -/
theorem not_isPauliEncoding_rephased :
    (rephased fun t => if t = 0 then 1 else omega).toLinearMap.range =
        stabilizerCodeSpace repetition ∧
      ¬ IsPauliEncoding repetition (rephased fun t => if t = 0 then 1 else omega) := by
  refine ⟨range_rephased _, fun h => ?_⟩
  obtain ⟨Q, ⟨n, c, d, hQ⟩, hQV⟩ :=
    (h.mem_pauliGroup_iff _).mp (pauli_mem (fun _ : Fin 1 => 1) 0)
  have h0 := congrArg (fun v : QubitSpace (Fin 2) => v.ofLp fun _ => 1)
    (hQV (EuclideanSpace.single 0 1))
  simp [rephased_single, vec, hQ, pauli_single, pauliXString_apply_single,
    pauliZString_apply_single, mul_apply_eq_comp, PiLp.single_apply, bitSign_zero] at h0
  have hI := omega_sq
  rw [Circle.coe_mul] at hI
  have h4 : (omega : ℂ) ^ 4 = -1 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_two (omega : ℂ), hI, Complex.I_sq]
  split_ifs at h0
  · rw [← h0, ← pow_mul, mul_comm, pow_mul, Complex.I_pow_four, one_pow] at h4
    norm_num at h4
  · exact Circle.coe_ne_zero omega h0.symm

/-- An encoding maps onto the code space of the group that it is taken for: the identity of two
qubits does not encode the repetition code. -/
theorem not_isPauliEncoding_id :
    ¬ IsPauliEncoding repetition (LinearIsometry.id : QubitSpace (Fin 2) →ₗᵢ[ℂ] _) := by
  intro h
  have hm : EuclideanSpace.single (![0, 1] : Fin 2 → ZMod 2) (1 : ℂ) ∈
      stabilizerCodeSpace repetition := h.range_eq ▸ ⟨_, rfl⟩
  simpa using (mem_codeSpace_iff _).mp hm ![0, 1] (by simp)

/-- Two elements of the Pauli group commute up to a sign. -/
theorem pauli_commute_sign {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)}
    (hP : P ∈ pauliGroup ι) (hQ : Q ∈ pauliGroup ι) : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (P : QubitSpace ι →L[ℂ] QubitSpace ι) * Q = ε • ((Q : QubitSpace ι →L[ℂ] QubitSpace ι) * P) := by
  obtain ⟨n, a, b, hP⟩ := hP
  obtain ⟨m, c, d, hQ⟩ := hQ
  refine ⟨bitSign (b ⬝ᵥ c + d ⬝ᵥ a), ?_, ?_⟩
  · rcases bit_eq_zero_or_one (b ⬝ᵥ c + d ⬝ᵥ a) with h | h <;> simp [h, bitSign_one]
  · rw [hP, hQ, show pauliXString a * pauliZString b = pauliString a b from rfl,
      show pauliXString c * pauliZString d = pauliString c d from rfl, smul_mul_smul_comm,
      smul_mul_smul_comm, pauliString_mul_comm, smul_smul, smul_smul, mul_comm (Complex.I ^ n),
      mul_comm (bitSign _)]

/-- An element of the code space is fixed by the stabilizer group. -/
theorem apply_eq_of_mem {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))} {v : QubitSpace ι} :
    v ∈ stabilizerCodeSpace S ↔ ∀ s ∈ S, (s : QubitSpace ι →L[ℂ] QubitSpace ι) v = v := by
  simp only [stabilizerCodeSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff, one_smul,
    ContinuousLinearMap.coe_coe]

/-- A physical Pauli operator that implements an encoded one commutes with the stabilizer group:
it is a logical operator. -/
theorem commute_of_intertwines {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    {V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι} (hS : IsStabilizerGroup S) (hV : IsPauliEncoding S V)
    {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hQ : Q ∈ pauliGroup ι)
    {P : QubitSpace κ →L[ℂ] QubitSpace κ}
    (h : ∀ ψ, (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) = V (P ψ)) :
    ∀ s ∈ S, Commute Q s := by
  intro s hs
  obtain ⟨ε, hε, hsQ⟩ := pauli_commute_sign hQ (hS.le_pauliGroup hs)
  have hmem : ∀ φ, V φ ∈ stabilizerCodeSpace S := fun φ => hV.range_eq ▸ ⟨φ, rfl⟩
  set e : QubitSpace κ := EuclideanSpace.single 0 1 with he
  have h1 : (s : QubitSpace ι →L[ℂ] QubitSpace ι) (V e) = V e := apply_eq_of_mem.mp (hmem e) s hs
  have h2 : (s : QubitSpace ι →L[ℂ] QubitSpace ι) (V (P e)) = V (P e) :=
    apply_eq_of_mem.mp (hmem _) s hs
  have h3 := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι => O (V e)) hsQ
  simp only [mul_apply_eq_comp, smul_apply, h1, h, h2] at h3
  have hne : V (P e) ≠ 0 := by
    intro h0
    have h4 : (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V e) = 0 := by rw [h, h0]
    have h5 := congrArg (fun v => (star (Q : QubitSpace ι →L[ℂ] QubitSpace ι) :
      QubitSpace ι →L[ℂ] QubitSpace ι) v) h4
    rw [← mul_apply_eq_comp, Unitary.coe_star_mul_self, one_apply_eq_self, map_zero] at h5
    have h6 : e = 0 := V.injective (by rw [h5, map_zero])
    simp [he] at h6
  rcases hε with rfl | rfl
  · exact Subtype.ext (by simpa using hsQ)
  · refine absurd ?_ hne
    have h7 : (2 : ℂ) • V (P e) = 0 := by rw [two_smul]; nth_rw 1 [h3]; simp
    simpa using h7

/-- A physical Pauli operator that carries the code space into itself encodes a Pauli operator,
as soon as every encoded Pauli operator is implemented by a physical one. -/
theorem exists_pauli_of_mapsTo {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι}
    (hV : ∀ P ∈ pauliGroup κ, ∃ Q ∈ pauliGroup ι, ∀ ψ : QubitSpace κ,
      (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) =
        V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) ψ))
    {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hQ : Q ∈ pauliGroup ι)
    (hmaps : ∀ ψ, (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) ∈ V.toLinearMap.range) :
    ∃ P ∈ pauliGroup κ, ∀ ψ, (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) =
      V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) ψ) := by
  set W : QubitSpace κ →L[ℂ] QubitSpace κ := ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
    (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap with hW
  have hVW : ∀ ψ, V (W ψ) = (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) := by
    intro ψ
    have hm := hmaps ψ
    obtain ⟨φ, hφ⟩ := hm
    simp only [LinearIsometry.coe_toLinearMap] at hφ
    have hid : ∀ χ, ContinuousLinearMap.adjoint V.toContinuousLinearMap (V χ) = χ := fun χ =>
      ext_inner_right ℂ fun v => by
        rw [ContinuousLinearMap.adjoint_inner_left]
        exact V.inner_map_map χ v
    rw [← hφ, hW]
    simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap, ← hφ, hid]
  have hsign : ∀ P ∈ pauliGroup κ, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      W * (P : QubitSpace κ →L[ℂ] QubitSpace κ) =
        ε • ((P : QubitSpace κ →L[ℂ] QubitSpace κ) * W) := by
    intro P hP
    obtain ⟨Q', hQ', hQV⟩ := hV P hP
    obtain ⟨ε, hε, h⟩ := pauli_commute_sign hQ hQ'
    refine ⟨ε, hε, ContinuousLinearMap.ext fun ψ => V.injective ?_⟩
    have h2 := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι => O (V ψ)) h
    simp only [mul_apply_eq_comp, smul_apply, hQV, ← hVW] at h2
    simpa [mul_apply_eq_comp, smul_apply, map_smul] using h2
  have hbit : ∀ ε : ℂ, ε = 1 ∨ ε = -1 → ∃ t : ZMod 2, bitSign t = ε := fun ε h =>
    h.elim (fun e => ⟨0, by simp [e]⟩) fun e => ⟨1, by simp [e, bitSign_one]⟩
  have hx : ∀ f, ∃ t : ZMod 2, W * pauliX f = bitSign t • (pauliX f * W) := fun f => by
    obtain ⟨ε, hε, h⟩ := hsign _ (pauli_mem (Pi.single f 1) 0)
    obtain ⟨t, rfl⟩ := hbit ε hε
    exact ⟨t, by simpa [pauli, pauliX_eq_pauliXString, pauliZString_zero] using h⟩
  have hz : ∀ f, ∃ t : ZMod 2, W * pauliZ f = bitSign t • (pauliZ f * W) := fun f => by
    obtain ⟨ε, hε, h⟩ := hsign _ (pauli_mem 0 (Pi.single f 1))
    obtain ⟨t, rfl⟩ := hbit ε hε
    exact ⟨t, by simpa [pauli, pauliZ_eq_pauliZString, pauliXString_zero] using h⟩
  choose b hb using hx
  choose a ha using hz
  have hR : SupportedOn ∅ (pauliString a b * W) :=
    (supportedOn_iff_commute ∅ _).mpr fun f _ => by
      refine ⟨?_, ?_⟩
      · rw [mul_assoc, hb, mul_smul_comm, ← mul_assoc, pauliString_mul_pauliX, smul_mul_assoc,
          smul_smul, bitSign_mul_self, one_smul, mul_assoc]
      · rw [mul_assoc, ha, mul_smul_comm, ← mul_assoc, pauliString_mul_pauliZ, smul_mul_assoc,
          smul_smul, bitSign_mul_self, one_smul, mul_assoc]
  obtain ⟨c, hc⟩ := (supportedOn_empty_iff _).mp hR
  have hWc : W = (bitSign (b ⬝ᵥ a) * c) • pauliString a b := by
    have h := congrArg (fun O => bitSign (b ⬝ᵥ a) • (pauliString a b * O)) hc
    simp only [← mul_assoc, pauliString_mul_self, smul_mul_assoc, one_mul, smul_smul,
      bitSign_mul_self, one_smul, mul_smul_comm, mul_one] at h
    exact h
  set z : ℂ := bitSign (b ⬝ᵥ a) * c
  obtain ⟨r, hr, hQQ⟩ := pauliGroup_mul_self hQ
  have hWW : W * W = r • (1 : QubitSpace κ →L[ℂ] QubitSpace κ) :=
    ContinuousLinearMap.ext fun ψ => V.injective (by
      have h2 := congrArg (fun O : QubitSpace ι →L[ℂ] QubitSpace ι => O (V ψ)) hQQ
      simp only [mul_apply_eq_comp, ← hVW, smul_apply, one_apply_eq_self] at h2
      simpa [mul_apply_eq_comp, map_smul] using h2)
  have hz2 : z * z * bitSign (b ⬝ᵥ a) = r := by
    refine smul_unitary_injective (1 : unitary (QubitSpace κ →L[ℂ] QubitSpace κ)) ?_
    rw [OneMemClass.coe_one, ← hWW, hWc, smul_mul_smul_comm, pauliString_mul_self, smul_smul]
  have hn : ∃ n : ℕ, z = Complex.I ^ n := by
    have : z * z = 1 ∨ z * z = -1 := by
      rcases bit_eq_zero_or_one (b ⬝ᵥ a) with hb | hb <;> rcases hr with hr | hr <;>
        simp only [hb, hr, bitSign_zero, bitSign_one] at hz2
      · left; linear_combination hz2
      · right; linear_combination hz2
      · right; linear_combination -hz2
      · left; linear_combination -hz2
    rcases this with h | h
    · rcases mul_self_eq_one_iff.mp h with h | h
      · exact ⟨0, by simp [h]⟩
      · exact ⟨2, by simp [h]⟩
    · have : z * z = Complex.I * Complex.I := by rw [h, Complex.I_mul_I]
      rcases mul_self_eq_mul_self_iff.mp this with h | h
      · exact ⟨1, by simp [h]⟩
      · exact ⟨3, by simp [h, pow_succ]⟩
  obtain ⟨n, hn⟩ := hn
  refine ⟨⟨W, ?_⟩, ⟨n, a, b, by rw [← hn]; exact hWc⟩, fun ψ => (hVW ψ).symm⟩
  rw [hWc, hn]
  exact Unitary.smul_mem_of_mem (pow_mem (by simp [Unitary.mem_iff]) n)
    (pauliXString_mul_pauliZString_mem_unitary a b)

/-- It suffices that every encoded Pauli operator is a physical one: the converse follows. -/
theorem isPauliEncoding_of_forall {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    {V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι} (hS : IsStabilizerGroup S)
    (hrange : V.toLinearMap.range = stabilizerCodeSpace S)
    (hV : ∀ P ∈ pauliGroup κ, ∃ Q ∈ pauliGroup ι, ∀ ψ : QubitSpace κ,
      (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) =
        V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) ψ)) :
    IsPauliEncoding S V := by
  refine ⟨hS, hrange, fun P => ⟨hV P, ?_⟩⟩
  rintro ⟨Q, hQ, h⟩
  obtain ⟨P', hP', h'⟩ := exists_pauli_of_mapsTo hV hQ fun ψ => ⟨_, (h ψ).symm⟩
  rwa [show P = P' from Subtype.ext (ContinuousLinearMap.ext fun ψ =>
    V.injective ((h ψ).symm.trans (h' ψ)))]

/-- Every Pauli operator that commutes with the stabilizer group implements an encoded Pauli
operator, so the encoded Pauli operators are exactly the restrictions of the logical ones. -/
theorem exists_pauli_of_commute {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    {V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι} (hV : IsPauliEncoding S V)
    {Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hQ : Q ∈ pauliGroup ι)
    (hQS : ∀ s ∈ S, Commute Q s) :
    ∃ P ∈ pauliGroup κ, ∀ ψ, (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) =
      V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) ψ) := by
  refine exists_pauli_of_mapsTo (fun P => (hV.mem_pauliGroup_iff P).mp) hQ fun ψ => ?_
  rw [hV.range_eq, apply_eq_of_mem]
  intro s hs
  have h1 : (s : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) = V ψ :=
    apply_eq_of_mem.mp (hV.range_eq ▸ ⟨ψ, rfl⟩) s hs
  have h2 := congrArg (fun O : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) =>
    (O : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ)) (hQS s hs).eq
  simp only [Submonoid.coe_mul, mul_apply_eq_comp, h1] at h2
  exact h2.symm

/-- The encoded Pauli group is the set of the `V† Q V`, for `Q` running over the physical Pauli
operators that preserve the code space. -/
theorem encodedPauli_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))}
    {V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι} (hV : IsPauliEncoding S V) :
    {O : QubitSpace κ →L[ℂ] QubitSpace κ | ∃ Q ∈ pauliGroup ι,
        (∀ v ∈ stabilizerCodeSpace S,
          (Q : QubitSpace ι →L[ℂ] QubitSpace ι) v ∈ stabilizerCodeSpace S) ∧
        O = ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
          (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap} =
      Subtype.val '' (pauliGroup κ : Set (unitary (QubitSpace κ →L[ℂ] QubitSpace κ))) := by
  have hid : ∀ χ, ContinuousLinearMap.adjoint V.toContinuousLinearMap (V χ) = χ := fun χ =>
    ext_inner_right ℂ fun v => by
      rw [ContinuousLinearMap.adjoint_inner_left]
      exact V.inner_map_map χ v
  have key : ∀ (P : unitary (QubitSpace κ →L[ℂ] QubitSpace κ))
      (Q : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)),
      (∀ ψ, (Q : QubitSpace ι →L[ℂ] QubitSpace ι) (V ψ) =
        V ((P : QubitSpace κ →L[ℂ] QubitSpace κ) ψ)) →
      (P : QubitSpace κ →L[ℂ] QubitSpace κ) =
        ContinuousLinearMap.adjoint V.toContinuousLinearMap ∘L
          (Q : QubitSpace ι →L[ℂ] QubitSpace ι) ∘L V.toContinuousLinearMap := fun P Q h => by
    ext1 ψ
    simp [h, hid]
  refine Set.ext fun O => ⟨?_, ?_⟩
  · rintro ⟨Q, hQ, hC, rfl⟩
    obtain ⟨P, hP, h⟩ := exists_pauli_of_mapsTo (fun P => (hV.mem_pauliGroup_iff P).mp) hQ
      fun ψ => hV.range_eq.symm ▸ hC _ (hV.range_eq ▸ ⟨ψ, rfl⟩)
    exact ⟨P, hP, key P Q h⟩
  · rintro ⟨P, hP, rfl⟩
    obtain ⟨Q, hQ, h⟩ := (hV.mem_pauliGroup_iff P).mp hP
    refine ⟨Q, hQ, fun v hv => ?_, key P Q h⟩
    obtain ⟨ψ, rfl⟩ := hV.range_eq.symm ▸ hv
    exact hV.range_eq ▸ ⟨_, (h ψ).symm⟩

/-- The repetition encoding is an encoding, under which moreover every Pauli operator that
commutes with the stabilizer group restricts to an encoded Pauli operator. -/
theorem isPauliEncoding_rephased_one :
    IsPauliEncoding repetition (rephased 1) ∧
      ∀ Q ∈ pauliGroup (Fin 2), (∀ s ∈ repetition, Commute Q s) →
        ∃ P ∈ pauliGroup (Fin 1), ∀ ψ, (Q : QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))
          (rephased 1 ψ) = rephased 1 ((P : QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)) ψ) := by
  have hmem : ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (n : ℕ) (u v : κ → ZMod 2),
      ∃ P ∈ pauliGroup κ, (P : QubitSpace κ →L[ℂ] QubitSpace κ) =
        Complex.I ^ n • (pauliXString u * pauliZString v) := by
    intro κ _ _ n u v
    have hI : (Complex.I ^ n) • (pauliXString u * pauliZString v) ∈
        unitary (QubitSpace κ →L[ℂ] QubitSpace κ) := by
      refine Unitary.smul_mem_of_mem ?_ (pauliXString_mul_pauliZString_mem_unitary u v)
      exact pow_mem (by simp [Unitary.mem_iff]) n
    exact ⟨⟨_, hI⟩, ⟨n, u, v, rfl⟩, rfl⟩
  refine ⟨isPauliEncoding_of_forall isStabilizerGroup_repetition (range_rephased 1) ?_, ?_⟩
  · rintro P ⟨n, a, b, hP⟩
    obtain ⟨Q, hQ, hQe⟩ := hmem n (fun _ : Fin 2 => a 0) ![b 0, 0]
    exact ⟨Q, hQ, fun ψ => by
      rw [hQe, hP]; exact rephased_one_intertwines n _ _ a b (fun _ => rfl) (by simp) ψ⟩
  · rintro Q ⟨n, c, d, hQ⟩ hcomm
    have hc : c 0 = c 1 := by
      have h := hcomm zz (Subgroup.mem_zpowers zz)
      have h' := congrArg (fun s : unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) =>
        ((s : QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2)) (EuclideanSpace.single 0 1)).ofLp c) h.eq
      simp only [Submonoid.coe_mul, hQ, coe_zz, mul_apply_eq_comp, smul_apply,
        pauliZString_apply_single, pauliXString_apply_single, dotProduct_zero, if_true, one_smul,
        map_smul, zero_add, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, mul_one] at h'
      by_contra hne
      have h1 : (1 : Fin 2 → ZMod 2) ⬝ᵥ c ≠ 0 :=
        (by decide : ∀ c : Fin 2 → ZMod 2, c 0 ≠ c 1 → (1 : Fin 2 → ZMod 2) ⬝ᵥ c ≠ 0) c hne
      rw [if_neg h1] at h'
      have h2 : (2 : ℂ) * Complex.I ^ n = 0 := by linear_combination h'
      simp [Complex.I_ne_zero] at h2
    obtain ⟨P, hP, hPe⟩ := hmem n (fun _ : Fin 1 => c 0) (fun _ => d 0 + d 1)
    refine ⟨P, hP, fun ψ => ?_⟩
    rw [hQ, hPe]
    exact rephased_one_intertwines n c d _ _ (fun k => by fin_cases k <;> simp [hc]) rfl ψ

/-- An encoding reaches the whole code space: the repetition encoding does not encode the code
without stabilizers, whose code space contains `|0 1⟩`. -/
theorem not_isPauliEncoding_bot_rephased :
    ¬ IsPauliEncoding (⊥ : Subgroup (unitary (QubitSpace (Fin 2) →L[ℂ] QubitSpace (Fin 2))))
      (rephased 1) := by
  intro h
  have hm : EuclideanSpace.single (![0, 1] : Fin 2 → ZMod 2) (1 : ℂ) ∈
      stabilizerCodeSpace repetition := by
    rw [← range_rephased 1, h.range_eq]
    simp [apply_eq_of_mem]
  simpa using (mem_codeSpace_iff _).mp hm ![0, 1] (by simp)

/-- A single state does not encode a bare qubit: the image is smaller than the code space. -/
theorem not_isPauliEncoding_bot_state (V : QubitSpace (Fin 0) →ₗᵢ[ℂ] QubitSpace (Fin 1)) :
    ¬ IsPauliEncoding (⊥ : Subgroup (unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1)))) V := by
  intro h
  have htop : V.toLinearMap.range = ⊤ := by
    rw [h.range_eq, Submodule.eq_top_iff']
    simp [apply_eq_of_mem]
  have hle := LinearMap.finrank_le_finrank_of_injective
    (f := (LinearEquiv.ofBijective V.toLinearMap
      ⟨V.injective, LinearMap.range_eq_top.mp htop⟩).symm.toLinearMap) (LinearEquiv.injective _)
  simp [finrank_euclideanSpace] at hle

/-- The trivial group is a stabilizer group. -/
theorem isStabilizerGroup_bot (ι : Type*) [Fintype ι] [DecidableEq ι] :
    IsStabilizerGroup (⊥ : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) := by
  refine ⟨bot_le, fun s hs t ht => ?_, fun h => ?_⟩
  · obtain rfl := Subgroup.mem_bot.mp hs
    exact Commute.one_left t
  · have := congrArg (fun s : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) =>
      ((s : QubitSpace ι →L[ℂ] QubitSpace ι) (EuclideanSpace.single 0 1)).ofLp 0)
      (Subgroup.mem_bot.mp h)
    norm_num [Unitary.coe_neg] at this

/-- Only groups of Pauli operators are encoded. -/
theorem le_pauliGroup_of_isPauliEncoding {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (S : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))
    (V : QubitSpace κ →ₗᵢ[ℂ] QubitSpace ι) (hV : IsPauliEncoding S V) : S ≤ pauliGroup ι :=
  hV.isStabilizerGroup.le_pauliGroup

/-- A group of unitaries that are no Pauli operators is not encoded: it gives no stabilizer
code. -/
theorem not_isPauliEncoding_rot (V : QubitSpace (Fin 1) →ₗᵢ[ℂ] QubitSpace (Fin 2)) :
    ¬ IsPauliEncoding (Subgroup.zpowers (CliffordTest.rot (0 : Fin 2) omega)) V := fun h =>
  (CliffordTest.tGate_mem_three_not_two (0 : Fin 2)).2
    (Subgroup.le_normalizer (h.isStabilizerGroup.le_pauliGroup (Subgroup.mem_zpowers _)))

/-- For the code without stabilizers the encodings are the Clifford operators. -/
theorem isPauliEncoding_bot_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (W : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsPauliEncoding (⊥ : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι)))
        (Unitary.linearIsometryEquiv W).toLinearIsometry ↔ W ∈ cliffordGroup ι := by
  have hrange : (Unitary.linearIsometryEquiv W).toLinearIsometry.toLinearMap.range =
      stabilizerCodeSpace (⊥ : Subgroup (unitary (QubitSpace ι →L[ℂ] QubitSpace ι))) := by
    rw [show (Unitary.linearIsometryEquiv W).toLinearIsometry.toLinearMap.range = ⊤ from
      LinearMap.range_eq_top.mpr (Unitary.linearIsometryEquiv W).surjective]
    symm
    simp [Submodule.eq_top_iff', apply_eq_of_mem]
  rw [CliffordTest.mem_cliffordGroup_iff]
  constructor
  · intro hV P hP
    obtain ⟨Q, hQ, h⟩ := (hV.mem_pauliGroup_iff P).mp hP
    have h' : Q * W = W * P := Subtype.ext (ContinuousLinearMap.ext h)
    rwa [← h', mul_inv_cancel_right]
  · intro h
    refine isPauliEncoding_of_forall (isStabilizerGroup_bot ι) hrange fun P hP =>
      ⟨W * P * W⁻¹, h P hP, fun ψ => ?_⟩
    show ((W * P * W⁻¹ * W : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) ψ =
      ((W * P : unitary _) : QubitSpace ι →L[ℂ] QubitSpace ι) ψ
    rw [inv_mul_cancel_right]

/-- Not every basis of the code space gives an encoding. -/
theorem exists_not_isPauliEncoding_bot :
    ∃ V : QubitSpace (Fin 1) ≃ₗᵢ[ℂ] QubitSpace (Fin 1),
      ¬ IsPauliEncoding (⊥ : Subgroup (unitary (QubitSpace (Fin 1) →L[ℂ] QubitSpace (Fin 1))))
        V.toLinearIsometry :=
  ⟨Unitary.linearIsometryEquiv (CliffordTest.rot 0 omega), fun h =>
    (CliffordTest.tGate_mem_three_not_two 0).2 ((isPauliEncoding_bot_iff _).mp h)⟩

end PauliEncodingTest

end Quantum
