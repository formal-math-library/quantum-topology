import Canon.Lemmas.Quantum.Support.Calculus
import Canon.Published.Quantum.LocalityPreserving
import Canon.Quantum.LatticeDist.Sanity
import Canon.Quantum.LocalCircuit.Sanity
import Canon.Quantum.Relabel.Sanity
import Canon.Quantum.SiteOperator.Sanity

/-!
# Tests for locality-preserving unitary operators

* The definition in terms of operators supported on a set of sites, and for qubits in terms of the
  operators `O_A ⊗ Id`; for a symmetric distance, one of the two evolutions is enough.
* The identity, inverses, products, and larger spreads.
* A gate has the diameter of its set of sites as a spread, and a circuit of depth `t` and range `w`
  has spread `t * w`.
* The exact spreads of the permutations of the qubits, of the translations of a discrete torus and
  of a controlled-NOT.
-/

namespace Published.Quantum

namespace LocalityPreservingTest

open _root_.Quantum

section Sites

variable {X : Type*} [Fintype X] [DecidableEq X] {L : X → Type*} [∀ x, Fintype (L x)]
  [∀ x, DecidableEq (L x)] {dist : X → X → ℕ} {ρ σ : ℕ}
  {U V : unitary (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))}

/-- A unitary has spread at most `ρ` exactly when both conjugations take the operators supported on
a set `A` of sites to operators supported on the `ρ`-neighbourhood of `A`, for every `A`. -/
theorem isLocalityPreserving_iff_subset :
    IsLocalityPreserving dist ρ U ↔
      ∀ (A : Set X) (O : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)),
        support O ⊆ A → support (U.1 * O * star U.1) ⊆ {b | ∃ a ∈ A, dist a b ≤ ρ} ∧
          support (star U.1 * O * U.1) ⊆ {b | ∃ a ∈ A, dist a b ≤ ρ} :=
  ⟨fun h _ O hO => ⟨fun b hb => (h O).1 b hb |>.imp fun _ ha => ⟨hO ha.1, ha.2⟩,
    fun b hb => (h O).2 b hb |>.imp fun _ ha => ⟨hO ha.1, ha.2⟩⟩,
    fun h O => ⟨fun _ hb => (h _ O subset_rfl).1 hb, fun _ hb => (h _ O subset_rfl).2 hb⟩⟩

/-- The identity has spread `0`. -/
theorem isLocalityPreserving_one (h : ∀ a, dist a a = 0) :
    IsLocalityPreserving dist 0
      (1 : unitary (EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x))) :=
  fun O => by simpa using fun b hb => ⟨b, hb, h b⟩

/-- On a single qubit, for the distance `0`, the identity has spread at most `1`. -/
theorem isLocalityPreserving_one_qubit :
    IsLocalityPreserving (L := fun _ : Fin 1 => Fin 2) (fun _ _ => 0) 1 1 :=
  fun O => by simp +contextual [Fin.exists_fin_one]

/-- A larger spread is a weaker condition. -/
theorem isLocalityPreserving_mono (h : IsLocalityPreserving dist ρ U) (hρ : ρ ≤ σ) :
    IsLocalityPreserving dist σ U :=
  fun O => ⟨fun b hb => ((h O).1 b hb).imp fun _ ha => ⟨ha.1, ha.2.trans hρ⟩,
    fun b hb => ((h O).2 b hb).imp fun _ ha => ⟨ha.1, ha.2.trans hρ⟩⟩

/-- The inverse has the same spread. -/
theorem isLocalityPreserving_inv (h : IsLocalityPreserving dist ρ U) :
    IsLocalityPreserving dist ρ U⁻¹ :=
  fun O => by
    have h1 : (U⁻¹).1 = star U.1 := rfl
    rw [h1, star_star]
    exact ⟨(h O).2, (h O).1⟩

/-- The spread of a product is at most the sum of the spreads. -/
theorem isLocalityPreserving_mul (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    (hU : IsLocalityPreserving dist ρ U) (hV : IsLocalityPreserving dist σ V) :
    IsLocalityPreserving dist (ρ + σ) (U * V) := by
  intro O
  have h1 : (U * V).1 * O * star (U * V).1 = U.1 * (V.1 * O * star V.1) * star U.1 := by
    simp [mul_assoc]
  have h2 : star (U * V).1 * O * (U * V).1 = star V.1 * (star U.1 * O * U.1) * V.1 := by
    simp [mul_assoc]
  rw [h1, h2]
  constructor
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := (hU _).1 b hb
    obtain ⟨a, ha, hac⟩ := (hV _).1 c hc
    exact ⟨a, ha, (htri a c b).trans (by omega)⟩
  · intro b hb
    obtain ⟨c, hc, hcb⟩ := (hV _).2 b hb
    obtain ⟨a, ha, hac⟩ := (hU _).2 c hc
    exact ⟨a, ha, (htri a c b).trans (by omega)⟩

/-- A gate that acts on a set of sites of diameter at most `ρ` has spread at most `ρ`. -/
theorem isLocalityPreserving_gate (hself : ∀ a, dist a a = 0)
    (h : ∀ a ∈ support U.1, ∀ b ∈ support U.1, dist a b ≤ ρ) : IsLocalityPreserving dist ρ U := by
  have key : ∀ (V : EuclideanSpace ℂ (∀ x, L x) →L[ℂ] EuclideanSpace ℂ (∀ x, L x)),
      V * star V = 1 → (∀ a ∈ support V, ∀ b ∈ support V, dist a b ≤ ρ) →
      ∀ O, ∀ b ∈ support (V * O * star V), ∃ a ∈ support O, dist a b ≤ ρ := by
    intro V hV hd O b hb
    by_cases hdis : Disjoint (support V) (support O)
    · rw [SiteOperatorTest.mul_comm_of_disjoint_support hdis, mul_assoc, hV, mul_one] at hb
      exact ⟨b, hb, (hself b).trans_le (Nat.zero_le _)⟩
    · obtain ⟨a, ha, ha'⟩ := Set.not_disjoint_iff.mp hdis
      rcases SiteOperatorTest.support_mul_subset _ _ hb with hb | hb
      · rcases SiteOperatorTest.support_mul_subset _ _ hb with hb | hb
        · exact ⟨a, ha', hd a ha b hb⟩
        · exact ⟨b, hb, (hself b).trans_le (Nat.zero_le _)⟩
      · rw [SiteOperatorTest.support_star] at hb
        exact ⟨a, ha', hd a ha b hb⟩
  refine fun O => ⟨key U.1 (Unitary.coe_mul_star_self U) h O, ?_⟩
  have h2 := key (star U.1) (by rw [star_star]; exact Unitary.coe_star_mul_self U)
    (by rwa [SiteOperatorTest.support_star]) O
  rwa [star_star] at h2

end Sites

section Qubits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {dist : ι → ι → ℕ} {ρ w t : ℕ}

/-- On a register of qubits, a unitary has spread at most `ρ` exactly when both conjugations take
the operators of the form `O_A ⊗ Id`, for a set `A` of qubits, to operators of this form for the
`ρ`-neighbourhood of `A`. -/
theorem isLocalityPreserving_iff_supportedOn (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsLocalityPreserving (L := fun _ => ZMod 2) dist ρ U ↔
      ∀ (A : Finset ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι), SupportedOn A O →
        SupportedOn {b | ∃ a ∈ A, dist a b ≤ ρ} (U.1 * O * star U.1) ∧
          SupportedOn {b | ∃ a ∈ A, dist a b ≤ ρ} (star U.1 * O * U.1) := by
  simp only [supportedOn_iff_support_subset, isLocalityPreserving_iff_subset, Finset.coe_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h A O hO => h A O hO, fun h A O hO => ?_⟩
  have h' := h (Set.toFinite A).toFinset O (by simpa using hO)
  simpa using h'

/-- A circuit of depth `t` whose gates have range `w` has spread at most `t * w`. -/
theorem isLocalityPreserving_of_isLocalCircuit (hself : ∀ a, dist a a = 0)
    (htri : ∀ a b c, dist a c ≤ dist a b + dist b c)
    {U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)} (hU : IsLocalCircuit dist w t U) :
    IsLocalityPreserving (L := fun _ => ZMod 2) dist (t * w) U := by
  refine (isLocalityPreserving_iff_supportedOn U).mpr fun A O hO =>
    ⟨LocalCircuitTest.supportedOn_lightCone hself htri t U hU A O hO, ?_⟩
  have h := LocalCircuitTest.supportedOn_lightCone hself htri t U⁻¹
    (LocalCircuitTest.isLocalCircuit_inv hU) A O hO
  have h1 : (U⁻¹).1 = star U.1 := rfl
  rwa [h1, star_star] at h

/-- For a symmetric distance, a bound on the spread of the evolution by `U` bounds that of the
reversed evolution. -/
theorem isLocalityPreserving_iff_of_symm (hsymm : ∀ a b, dist a b = dist b a)
    (U : unitary (QubitSpace ι →L[ℂ] QubitSpace ι)) :
    IsLocalityPreserving (L := fun _ => ZMod 2) dist ρ U ↔
      ∀ O : QubitSpace ι →L[ℂ] QubitSpace ι, ∀ b ∈ support (U.1 * O * star U.1),
        ∃ a ∈ support O, dist a b ≤ ρ := by
  refine ⟨fun h O => (h O).1, fun h O => ⟨h O, ?_⟩⟩
  obtain ⟨S, hS⟩ : ∃ S : Finset ι, (S : Set ι) = support O :=
    ⟨(Set.toFinite (support O)).toFinset, by simp⟩
  have hO : SupportedOn S O := (supportedOn_iff_support_subset S O).mpr hS.ge
  have huu : U.1 * star U.1 = 1 := Unitary.coe_mul_star_self U
  have huu' : star U.1 * U.1 = 1 := Unitary.coe_star_mul_self U
  have key : ∀ f, (∀ a ∈ S, ¬ dist a f ≤ ρ) → ∀ P, SupportedOn {f} P →
      star U.1 * O * U.1 * P = P * (star U.1 * O * U.1) := by
    intro f hf P hP
    have hc : O * (U.1 * P * star U.1) = U.1 * P * star U.1 * O := by
      refine SiteOperatorTest.mul_comm_of_disjoint_support (L := fun _ : ι => ZMod 2)
        (Set.disjoint_left.mpr fun b hb hb' => ?_)
      obtain ⟨a, ha, hab⟩ := h P b hb'
      have haf : a = f := by simpa using (supportedOn_iff_support_subset {f} P).mp hP ha
      exact hf b (by rw [← Finset.mem_coe, hS]; exact hb) (by rwa [hsymm, ← haf])
    calc star U.1 * O * U.1 * P = star U.1 * (O * (U.1 * P * star U.1)) * U.1 := by
          simp only [mul_assoc, huu', mul_one]
      _ = P * (star U.1 * O * U.1) := by
          rw [hc]
          simp only [← mul_assoc, huu', one_mul]
  have hsup : SupportedOn {b | ∃ a ∈ S, dist a b ≤ ρ} (star U.1 * O * U.1) := by
    refine (supportedOn_iff_commute _ _).mpr fun f hf => ?_
    have hf' : ∀ a ∈ S, ¬ dist a f ≤ ρ := by simpa using hf
    exact ⟨(key f hf' _ (LocalOperatorTest.supportedOn_pauliX f)).symm,
      (key f hf' _ (LocalOperatorTest.supportedOn_pauliZ f)).symm⟩
  intro b hb
  have h2 := (supportedOn_iff_support_subset _ _).mp hsup hb
  simpa [← hS] using h2

/-- The unitary operator that moves the state of the qubit `a` to the qubit `g a`, for a permutation
`g` of the qubits. -/
noncomputable def permUnitary (g : Equiv.Perm ι) : unitary (QubitSpace ι →L[ℂ] QubitSpace ι) :=
  Unitary.linearIsometryEquiv.symm
    (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (g.arrowCongr (Equiv.refl (ZMod 2))))

/-- Conjugation by a permutation of the qubits relabels them. -/
theorem permUnitary_conj (g : Equiv.Perm ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι) :
    (permUnitary g).1 * O * star (permUnitary g).1 = relabel g O := by
  rw [relabel_eq_conj]
  ext ψ x
  simp [permUnitary]

/-- Conjugation by the inverse of a permutation of the qubits relabels them backwards. -/
theorem star_permUnitary_conj (g : Equiv.Perm ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι) :
    star (permUnitary g).1 * O * (permUnitary g).1 = relabel g.symm O := by
  have h : permUnitary g.symm = (permUnitary g)⁻¹ := by
    rw [permUnitary, permUnitary, ← map_inv]
    exact congrArg _ (LinearIsometryEquiv.piLpCongrLeft_symm (p := 2) (𝕜 := ℂ) (E := ℂ)
      (g.arrowCongr (Equiv.refl (ZMod 2)))).symm
  have h1 : ((permUnitary g)⁻¹).1 = star (permUnitary g).1 := rfl
  rw [← permUnitary_conj, h, h1, star_star]

/-- Relabelling an operator moves its support. -/
theorem support_relabel (g : Equiv.Perm ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι) :
    support (L := fun _ => ZMod 2) (relabel g O) = g '' support O := by
  have key : ∀ (g : Equiv.Perm ι) (O : QubitSpace ι →L[ℂ] QubitSpace ι),
      support (L := fun _ => ZMod 2) (relabel g O) ⊆ g '' support O := by
    intro g O
    obtain ⟨S, hS⟩ : ∃ S : Finset ι, (S : Set ι) = support O :=
      ⟨(Set.toFinite (support O)).toFinset, by simp⟩
    have hO := (supportedOn_iff_commute S O).mp ((supportedOn_iff_support_subset S O).mpr hS.ge)
    rw [← hS, ← Finset.coe_image, ← supportedOn_iff_support_subset, supportedOn_iff_commute]
    intro f hf
    obtain ⟨e, rfl⟩ := g.surjective f
    obtain ⟨hx, hz⟩ := hO e fun he => hf (Finset.mem_image_of_mem g he)
    rw [← relabel_pauliZ, ← RelabelTest.relabel_pauliX]
    exact ⟨by rw [Commute, SemiconjBy, ← relabel_mul, ← relabel_mul, hx.eq],
      by rw [Commute, SemiconjBy, ← relabel_mul, ← relabel_mul, hz.eq]⟩
  refine (key g O).antisymm ?_
  rintro _ ⟨a, ha, rfl⟩
  rw [← RelabelTest.relabel_symm_relabel g O] at ha
  obtain ⟨b, hb, rfl⟩ := key _ _ ha
  simpa using hb

/-- A permutation `g` of the qubits has spread at most `ρ` exactly when it moves every qubit by a
distance of at most `ρ`, measured in both directions. -/
theorem isLocalityPreserving_permUnitary_iff (g : Equiv.Perm ι) :
    IsLocalityPreserving (L := fun _ => ZMod 2) dist ρ (permUnitary g) ↔
      ∀ a, dist a (g a) ≤ ρ ∧ dist (g a) a ≤ ρ := by
  simp only [IsLocalityPreserving, permUnitary_conj, star_permUnitary_conj, support_relabel]
  refine ⟨fun h a => ⟨?_, ?_⟩, fun h O => ⟨?_, ?_⟩⟩
  · simpa [SiteOperatorTest.support_pauliX] using (h (pauliX a)).1 (g a)
  · simpa [SiteOperatorTest.support_pauliX] using (h (pauliX (g a))).2 a
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, (h a).1⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by simpa using (h (g.symm a)).2⟩

/-- On the discrete torus `(ℤ/Nℤ)^D`, the translation by `v` has spread at most `ρ` exactly when
the distance from `v` to the origin is at most `ρ`. -/
theorem isLocalityPreserving_translation_iff {D N : ℕ} [NeZero N] (v : Fin D → ZMod N) :
    IsLocalityPreserving (L := fun _ => ZMod 2) torusDist ρ (permUnitary (Equiv.addRight v)) ↔
      torusDist v 0 ≤ ρ := by
  have h : ∀ a : Fin D → ZMod N, torusDist (a + v) a = torusDist v 0 := fun a => by
    simp [torusDist]
  simp [isLocalityPreserving_permUnitary_iff, h, LatticeDistTest.torusDist_comm _ (_ + v)]

/-- The controlled-NOT of the qubits `e` and `f` has spread at most `ρ` exactly when their distance
is at most `ρ`. -/
theorem isLocalityPreserving_cnot_iff (hself : ∀ a, dist a a = 0)
    (hsymm : ∀ a b, dist a b = dist b a) {e f : ι} (hef : e ≠ f) :
    IsLocalityPreserving (L := fun _ => ZMod 2) dist ρ
        ⟨LocalOperatorTest.cnot e f, CliffordTest.cnot_mem_unitary hef⟩ ↔
      dist e f ≤ ρ := by
  constructor
  · intro h
    have hconj : LocalOperatorTest.cnot e f * pauliX e * star (LocalOperatorTest.cnot e f) =
        pauliX e * pauliX f := by
      have hm : LocalOperatorTest.cnot e f * pauliX e =
          pauliX e * pauliX f * LocalOperatorTest.cnot e f :=
        CliffordTest.clm_ext_single fun y => by
          have h2 : (Pi.single f 1 + Pi.single f 1 : ι → ZMod 2) = 0 := by
            rw [← Pi.single_add, (by decide : (1 : ZMod 2) + 1 = 0), Pi.single_zero]
          rcases bit_eq_zero_or_one (y e) with hy | hy <;>
            simp [hy, mul_apply_eq_comp, LocalOperatorTest.cnot_apply_single hef,
              pauliX_eq_pauliXString, pauliXString_apply_single, add_left_comm, add_comm,
              (by decide : (1 : ZMod 2) + 1 = 0), h2]
      rw [hm, mul_assoc, Unitary.mul_star_self_of_mem (CliffordTest.cnot_mem_unitary hef), mul_one]
    have hf : f ∈ support (L := fun _ => ZMod 2) (pauliX e * pauliX f) := by
      by_contra hf
      have h1 : support (L := fun _ => ZMod 2) (pauliX e * (pauliX e * pauliX f)) ⊆ {f}ᶜ := by
        refine (SiteOperatorTest.support_mul_subset _ _).trans (Set.union_subset ?_ ?_)
        · simpa [SiteOperatorTest.support_pauliX] using hef.symm
        · simpa using hf
      rw [← mul_assoc, pauliX_mul_self, one_mul, SiteOperatorTest.support_pauliX] at h1
      exact h1 rfl rfl
    obtain ⟨a, ha, haf⟩ := (h (pauliX e)).1 f (hconj ▸ hf)
    rw [SiteOperatorTest.support_pauliX] at ha
    rwa [← Set.mem_singleton_iff.mp ha]
  · intro h
    refine isLocalityPreserving_gate hself fun a ha b hb => ?_
    have hs := (supportedOn_iff_support_subset _ _).mp (LocalOperatorTest.supportedOn_cnot e f)
    have ha' := hs ha
    have hb' := hs hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha' hb'
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · simp [hself]
    · exact h
    · rwa [hsymm]
    · simp [hself]

end Qubits

end LocalityPreservingTest

end Published.Quantum
