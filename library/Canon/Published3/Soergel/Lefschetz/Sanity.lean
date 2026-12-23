import Canon.Lemmas.Links3.Soergel.LinkCorrection
import Canon.Lemmas.Soergel.Yified.Lefschetz.Assembly
import Canon.Lemmas.Soergel.Yified.Lefschetz.Parity
import Canon.Published3.LinearAlgebra.HardLefschetz
import Canon.Published3.Soergel.Lefschetz
import Canon.Soergel.YifiedHomology.Sanity

/-!
# Tests for the second tautological operator and the hard Lefschetz property

The second tautological operator is computed on pure tensors, its commutator with a variable `y c`
is the linear form of that variable, and for the two choices of coefficients in the source it is the
operator `F 2` on the strict y-ification and the one that induces `F 2` on the y-ified homology. The
hard Lefschetz property is that of graded spaces on every line of parts along which the operator
moves; it gives isomorphisms between the parts of opposite weights, and two lines joined by an
operator have it for one centre only. Over a field of characteristic zero the y-ified homology of
every braid is Lefschetz; in characteristic two that of the unknot is not.
-/

namespace Published3.Soergel.LefschetzSanity

noncomputable section

open TensorProduct _root_.Soergel _root_.Soergel.YifiedHomologySanity _root_.Soergel.TwistedAction

variable {k : Type} [CommRing k]

section Operator

variable {ι α β V : Type} [Fintype ι] [Fintype α] [Fintype β] [AddCommGroup V] [Module k V]
  (x : α → Module.End k V) (ξ : β → Module.End k V) (u : Module.End k V) (G : ι → α → k)
  (A : β → β → k)

/-- The value on `p ⊗ v`. -/
theorem secondTautological_tmul (p : MvPolynomial ι k) (v : V) :
    secondTautological x ξ u G A (p ⊗ₜ[k] v) =
      ∑ c, MvPolynomial.pderiv c p ⊗ₜ[k] ∑ i, G c i • x i v +
        p ⊗ₜ[k] (u v + ∑ i, ∑ j, A i j • ξ i (ξ j v)) := by
  simp [secondTautological, LinearMap.sum_apply, TensorProduct.tmul_add]

/-- The commutator with the variable `y c` is the linear form of that variable. -/
theorem secondTautological_commutator (c : ι) :
    secondTautological x ξ u G A ∘ₗ
          LinearMap.rTensor V (LinearMap.mulLeft k (MvPolynomial.X c : MvPolynomial ι k)) -
        LinearMap.rTensor V (LinearMap.mulLeft k (MvPolynomial.X c : MvPolynomial ι k)) ∘ₗ
          secondTautological x ξ u G A =
      LinearMap.lTensor (MvPolynomial ι k) (∑ i, G c i • x i) := by
  classical
  refine TensorProduct.ext' fun p v => ?_
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearMap.mulLeft_apply, secondTautological_tmul, map_add, map_sum, LinearMap.lTensor_tmul,
    Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, TensorProduct.add_tmul,
    Finset.sum_add_distrib, LinearMap.sum_apply, LinearMap.smul_apply]
  rw [add_sub_add_right_eq_sub, add_sub_cancel_left, Finset.sum_eq_single c]
  · simp
  · intro d _ hd
    rw [Pi.single_eq_of_ne (Ne.symm hd)]
    simp
  · exact fun h => absurd (Finset.mem_univ c) h

/-- The operator that the library's proofs write with the coefficients of a class datum. -/
theorem secondTautological_eq_classOperator {κ : Type} [Fintype κ] (x ξ : κ → Module.End k V)
    (G : ι → κ → k) (A : κ → κ → k) :
    secondTautological x ξ u G A = classOperator x ξ u G A := by
  refine TensorProduct.ext' fun p v => ?_
  rw [secondTautological_tmul]
  simp [classOperator, extensionClass, coeffDeriv, coeffEnd_tmul, scalarEnd_tmul, quadraticPart,
    LinearMap.sum_apply, Fintype.linearCombination_apply, TensorProduct.tmul_add,
    TensorProduct.tmul_sum]

end Operator

section Action

variable {n : ℕ} {M : Soergel.BimoduleComplex k n} {σ : Equiv.Perm (Fin n)}

/-- With a variable for every strand, the coefficients `x i + x' (σ i)` and no correction it is
the operator `F 2` on the strict y-ification. -/
theorem secondTautological_eq_tautological (T : Soergel.TwistedAction M σ) :
    secondTautological (Sum.elim M.xl M.xr) T.ξ (T.u 2)
        (fun i => Sum.elim (Pi.single i 1) (Pi.single (σ i) 1)) 0 = T.tautological 2 := by
  refine TensorProduct.ext' fun p v => ?_
  rw [secondTautological_tmul]
  simp [TwistedAction.tautological, extensionClass, coeffDeriv, coeffEnd_tmul, scalarEnd_tmul,
    LinearMap.sum_apply, Pi.single_apply, hTwo_two, TensorProduct.tmul_add, add_comm]

open scoped Classical in
/-- With a variable for every cycle, the coefficient `2 x (B c)` for a strand `B c` of each cycle
`c` and the products `ξ i ξ j` of the strands `i` before `j` on one cycle as the correction it is
the operator that induces `F 2` on the y-ified homology. -/
theorem tautologicalHomology_two (T : Soergel.TwistedAction M σ)
    {B : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n} (hB : ∀ c, Quotient.mk _ (B c) = c)
    {p : Fin n → ℕ} (hp : ∀ a, (σ ^ p a) (B (Quotient.mk _ a)) = a ∧
      ∀ m, (σ ^ m) (B (Quotient.mk _ a)) = a → p a ≤ m) :
    T.linkClass B hB 2 = secondTautological (TwistedAction.hochschildX M Finset.univ)
      (T.hochschildXi Finset.univ) (T.hochschildU Finset.univ 2)
      (fun c => (2 : k) • Pi.single (B c) 1)
      (fun i j => if σ.SameCycle i j ∧ p i < p j then 1 else 0) := by
  refine TensorProduct.ext' fun q v => ?_
  rw [secondTautological_tmul, TwistedAction.linkClass, linkCorrection_two _ _ hB hp]
  simp only [coeffDeriv, coeffEnd_tmul, scalarEnd_tmul, LinearMap.add_apply, LinearMap.sum_apply,
    Module.End.mul_apply]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun c _ => congrArg _ ?_) (congrArg _
    (congrArg _ (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)))
  · simp [Pi.single_apply, two_smul]
  · split_ifs <;> simp

theorem exists_position (B : Quotient (Equiv.Perm.SameCycle.setoid σ) → Fin n)
    (hB : ∀ c, Quotient.mk _ (B c) = c) :
    ∃ p : Fin n → ℕ, ∀ a, (σ ^ p a) (B (Quotient.mk _ a)) = a ∧
      ∀ m, (σ ^ m) (B (Quotient.mk _ a)) = a → p a ≤ m :=
  exists_cyclePosition (lab := Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
    (fun _ _ => Quotient.eq) B fun _ => hB _

end Action

/-- A y-ified complex that vanishes in the internal degrees of one parity has such a homology. -/
theorem homologyPiece_eq_bot {k : Type} [CommRing k] {n : ℕ} {M : Soergel.BimoduleComplex k n}
    {σ : Equiv.Perm (Fin n)} (T : Soergel.TwistedAction M σ) {e : ℤ}
    (hM : ∀ a b : ℤ, Odd (a + e) → M.piece a b = ⊥) {a : ℤ} (j b : ℤ) (ha : Odd (a + e)) :
    T.homologyPiece a j b = ⊥ := by
  have hodd : ∀ a i : ℤ, Odd (a + e) → Odd (a + 2 * i + e) := fun a i h => by
    rw [Int.odd_iff] at h ⊢
    omega
  have hk : ∀ a b : ℤ, Odd (a + e) → M.hochschildPiece Finset.univ a j b = ⊥ := fun a b h => by
    rw [eq_bot_iff]
    rintro _ ⟨w, hw, rfl⟩
    have h0 : w = 0 := Subtype.ext (funext fun I => by
      have h1 := ((BimoduleComplex.mem_koszulPiece _ _).mp hw I).1
      rwa [hM _ _ (hodd a j h), Submodule.mem_bot] at h1)
    rw [h0]
    exact (Submodule.mem_bot k).mpr (map_zero _)
  have h1 : T.yifiedComplexPiece a j b = ⊥ := Submodule.span_eq_bot.mpr <| by
    rintro _ ⟨m, w, hw, rfl⟩
    rw [(Submodule.mem_bot k).mp ((hk _ _ (hodd a m.degree ha)).le hw), TensorProduct.tmul_zero]
  rw [eq_bot_iff]
  rintro _ ⟨v, hv, rfl⟩
  rw [show v = 0 from Subtype.ext ((Submodule.mem_bot k).mp (h1.le hv))]
  exact (Submodule.mem_bot k).mpr (map_zero _)

/-- The sign of the permutation of a braid word. -/
theorem sign_toPerm {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Equiv.Perm.sign (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w))) =
      (-1) ^ w.length := by
  induction w with
  | nil => simp [← FreeGroup.one_eq_mk]
  | cons x u ih =>
    rw [← List.singleton_append, ← FreeGroup.mul_mk, map_mul, map_mul, Equiv.Perm.sign_mul, ih,
      List.singleton_append, List.length_cons, pow_succ']
    congr 1
    obtain ⟨i, _ | _⟩ := x
    · rw [show FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ from rfl, map_inv,
        Braid.BraidGroup.mk_of, Braid.BraidGroup.toPerm_σ_inv]
      exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])
    · rw [show FreeGroup.mk [(i, true)] = FreeGroup.of i from rfl, Braid.BraidGroup.mk_of,
        Braid.BraidGroup.toPerm_σ]
      exact Equiv.Perm.sign_swap (by simp [Fin.ext_iff])

/-- A braid word has the parity of the number of its strands minus that of the components of its
closure. -/
theorem even_length_add {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    Even (w.length + n + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
      (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹))) := by
  set σ := (Braid.BraidGroup.toPerm n (Braid.BraidGroup.mk n (FreeGroup.mk w)))⁻¹ with hσ
  let e := (Finite.equivFin (Quotient (Equiv.Perm.SameCycle.setoid σ))).symm
  have h := Equiv.Perm.sign_eq_neg_one_pow_of_existsUnique_sameCycle σ (fun c => (e c).out)
    fun i => ⟨e.symm (Quotient.mk _ i), Quotient.exact ((Quotient.out_eq _).trans
      (e.apply_symm_apply _)), fun c hc => by
      rw [Equiv.eq_symm_apply, ← Quotient.out_eq (e c)]
      exact Quotient.sound hc⟩
  rw [hσ, Equiv.Perm.sign_inv, sign_toPerm] at h
  by_contra hc
  rw [Nat.not_even_iff_odd] at hc
  have h' : ((-1 : ℤˣ) ^ w.length) * (-1) ^ (n + Nat.card (Quotient
      (Equiv.Perm.SameCycle.setoid σ))) = 1 := by
    rw [h, ← pow_add]
    exact Even.neg_one_pow ⟨_, rfl⟩
  rw [← pow_add, Odd.neg_one_pow (by rwa [← add_assoc])] at h'
  exact absurd h' (by decide)

/-- A twisted action whose operators of every class datum are Lefschetz is Lefschetz. -/
theorem isLefschetzAction_of_isLefschetz {k : Type} [Field k] {n : ℕ}
    {M : Soergel.BimoduleComplex k n} {σ : Equiv.Perm (Fin n)} {T : Soergel.TwistedAction M σ}
    (hT : ∀ a b : ℤ, Odd (a + (n - Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) : ℤ)) →
      M.piece a b = ⊥) (h : T.IsLefschetz) : IsLefschetzAction T := by
  classical
  intro B hB
  obtain ⟨p, hp⟩ := exists_position B hB
  have hA := isClassDatum_cycleOrder (k := k) (lab := Quotient.mk (Equiv.Perm.SameCycle.setoid σ))
    (fun i => Quotient.sound (σ.sameCycle_apply_left.2 (Equiv.Perm.SameCycle.refl σ i))) B
    (fun i => hB _) hp
  have h1 := h _ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) Quotient.mk_surjective
    (fun i j => Quotient.eq) _ _ hA
  have hclass := (tautologicalHomology_two T hB hp).trans
    (secondTautological_eq_classOperator (T.hochschildU Finset.univ 2) _ _ _ _)
  have hF : T.tautologicalHomology B hB 2 = T.labelledClassAct hA := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    refine congrArg Submodule.Quotient.mk (Subtype.ext ((LinearMap.congr_fun hclass v.1).trans
      (LinearMap.congr_fun (congrArg (classOperator _ _ _ _)
        (funext fun i => funext fun j => if_congr ?_ rfl rfl)) v.1)))
    exact and_congr_left fun _ => ⟨fun h => Quotient.sound h, Quotient.exact⟩
  rw [hF]
  refine ⟨fun a j b hne => ?_, fun a j b v hv => ?_, fun m a j b hw => h1 a j b m ?_⟩
  · by_contra hodd
    refine hne (homologyPiece_eq_bot T hT j b ?_)
    rw [Int.not_even_iff_odd, Int.odd_iff] at hodd
    rw [Int.odd_iff]
    omega
  · have h2 := T.tautologicalHomology_link_mem_homologyPiece B hB 2 hv
    rw [hF] at h2
    exact h2
  · rwa [← Nat.card_eq_fintype_card]

/-- **The y-ified homology of every braid is Lefschetz**, over a field of characteristic zero. -/
theorem isLefschetzAction_rouquierAction (k : Type) [Field k] [CharZero k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) : IsLefschetzAction (Soergel.rouquierAction k n w) :=
  isLefschetzAction_of_isLefschetz
    (fun a b ha => rouquierEH_piece_eq_bot_of_odd w (by
      have h := even_length_add w
      rw [Int.odd_iff] at ha ⊢
      rw [Nat.even_iff] at h
      omega) b)
    (Soergel.isLefschetz_rouquierAction k n w)

/-- The y-ified homology `k[x, y, θ]` of the unlink is Lefschetz over a field of characteristic
zero. -/
theorem isLefschetzAction_regular (k : Type) [Field k] [CharZero k] (n : ℕ) :
    IsLefschetzAction (_root_.Soergel.TwistedAction.regular k n) := by
  refine isLefschetzAction_of_isLefschetz (fun a b ha => ?_)
    ((isLefschetz_cast_iff (TwistedAction.word k n []) (Braid.strandPerm_eq_toPerm_inv [])).mp
      (isLefschetz_rouquierAction k n []))
  have h := even_length_add (n := n) []
  rw [← Braid.strandPerm_eq_toPerm_inv] at h
  change Even (0 + n + Nat.card (Quotient (Equiv.Perm.SameCycle.setoid
    (1 : Equiv.Perm (Fin n))))) at h
  have ha' : Odd a := by
    rw [Int.odd_iff] at ha ⊢
    rw [Nat.even_iff] at h
    omega
  change (if b = 0 then polyPiece k n a else ⊥) = ⊥
  rw [polyPiece_eq_bot_of_odd k n ha', ite_self]

/-- In characteristic two the operator `F 2 = 2 x ∂/∂y` of the unknot is zero on the class of `y`,
so that the y-ified homology of the unknot is not Lefschetz. -/
theorem not_isLefschetzAction_unknot : ¬ IsLefschetzAction (TwistedAction.regular (ZMod 2) 1) := by
  intro h
  set c : Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 1))) := Quotient.mk _ 0
  have h1 := h (fun _ => 0) (mk_eq_of_forall_sameCycle sameCycle_one)
  have hy := (regular_degrees (k := ZMod 2) (n := 1) 0).2
  have hcard : Nat.card (Quotient (Equiv.Perm.SameCycle.setoid (1 : Equiv.Perm (Fin 1)))) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, ⟨c⟩⟩
  have h2 : ((2 : ℕ) : Module.End (ZMod 2)
      ((Soergel.regular (ZMod 2) 1).HochschildTotal Finset.univ)) = 0 := by
    rw [← map_natCast (algebraMap (ZMod 2) (Module.End (ZMod 2)
      ((Soergel.regular (ZMod 2) 1).HochschildTotal Finset.univ))) 2]
    exact (congrArg _ (show ((2 : ℕ) : ZMod 2) = 0 by decide)).trans (map_zero _)
  have h3 := (h1.bijOn 1 (-2) 0 2 (by rw [hcard]; norm_num)).injOn hy (zero_mem _) (by
    rw [pow_one, map_zero, unknot_tautological, h2, zero_mul, LinearMap.zero_apply]
    exact (hcls_eq_zero_iff _ _).mpr (TensorProduct.tmul_zero _ _))
  refine (regular_ne_zero (k := ZMod 2) (n := 1) 0).2.2.2 ?_
  change hcls (MvPolynomial.X c * 1) one₀ = 0
  rw [mul_one]
  exact h3

/-- The property is the hard Lefschetz property of a graded space on each line of parts along which
the operator moves. -/
theorem isLefschetz_iff_isHardLefschetz {V : Type} [AddCommGroup V] [Module k V]
    {P : ℤ → ℤ → ℤ → Submodule k V} {γ : ℤ} {F : Module.End k V} :
    IsLefschetz P γ F ↔ (∀ a j b, P a j b ≠ ⊥ → Even (a + 2 * j - γ)) ∧
      ∀ j c, IsHardLefschetz (fun i => P (γ - 2 * j + 2 * i) j (c - i)) F := by
  constructor
  · refine fun h => ⟨h.even, fun j c => ⟨fun i v hv => ?_, fun i => ?_⟩⟩
    · have := h.mem _ _ _ v hv
      rwa [show γ - 2 * j + 2 * i + 4 = γ - 2 * j + 2 * (i + 2) by ring,
        show c - i - 2 = c - (i + 2) by ring] at this
    · have := h.bijOn i (γ - 2 * j + 2 * -i) j (c - -i) (by ring)
      rwa [show γ - 2 * j + 2 * -i + 4 * i = γ - 2 * j + 2 * (i : ℤ) by ring,
        show c - -(i : ℤ) - 2 * i = c - i by ring] at this
  · rintro ⟨h, h'⟩
    refine ⟨h, fun a j b v hv => ?_, fun m a j b hm => ?_⟩
    · by_cases hP : P a j b = ⊥
      · rw [hP, Submodule.mem_bot] at hv
        rw [hv, map_zero]
        exact zero_mem _
      · obtain ⟨r, hr⟩ := h a j b hP
        obtain rfl : a = γ - 2 * j + 2 * r := by linarith
        have := (h' j (b + r)).mem r v (by rwa [add_sub_cancel_right])
        rwa [show γ - 2 * j + 2 * (r + 2) = γ - 2 * j + 2 * r + 4 by ring,
          show b + r - (r + 2) = b - 2 by ring] at this
    · obtain rfl : a = γ - 2 * j + 2 * -m := by linarith
      have := (h' j (b - m)).bijOn m
      rwa [show b - m - -(m : ℤ) = b by ring, show b - m - (m : ℤ) = b - 2 * m by ring,
        show γ - 2 * j + 2 * (m : ℤ) = γ - 2 * j + 2 * -m + 4 * m by ring] at this

/-- The parts of opposite weights are isomorphic. -/
theorem nonempty_equiv {V : Type} [AddCommGroup V] [Module k V] {P : ℤ → ℤ → ℤ → Submodule k V}
    {γ : ℤ} {F : Module.End k V} (h : IsLefschetz P γ F) (m : ℕ) (j b : ℤ) :
    Nonempty (P (γ - 2 * j - 2 * m) j b ≃ₗ[k] P (γ - 2 * j + 2 * m) j (b - 2 * m)) := by
  have h1 := h.bijOn m (γ - 2 * j - 2 * m) j b (by ring)
  rw [show γ - 2 * j - 2 * m + 4 * m = γ - 2 * j + 2 * m by ring] at h1
  exact ⟨LinearEquiv.ofBijective ((F ^ m).restrict h1.mapsTo)
    ⟨fun v w hvw => Subtype.ext (h1.injOn v.2 w.2 (congrArg Subtype.val hvw)), fun w =>
      let ⟨v, hv, hvw⟩ := h1.surjOn w.2
      ⟨⟨v, hv⟩, Subtype.ext hvw⟩⟩⟩

/-- A line has the hard Lefschetz property only for its own weight as the centre and only with the
operator zero. -/
theorem isLefschetz_line_iff (a₀ j₀ b₀ γ : ℤ) (c : ℚ) :
    IsLefschetz (fun a j b => if (a, j, b) = (a₀, j₀, b₀) then (⊤ : Submodule ℚ ℚ) else ⊥) γ
      (c • LinearMap.id) ↔ γ = a₀ + 2 * j₀ ∧ c = 0 := by
  have hpow : ∀ m : ℕ, ((0 : ℚ) • LinearMap.id : Module.End ℚ ℚ) ^ (m + 1) = 0 := fun m => by
    rw [zero_smul, zero_pow m.succ_ne_zero]
  constructor
  · intro h
    have hc : c = 0 := by
      have h1 := h.mem a₀ j₀ b₀ 1 (by rw [if_pos rfl]; trivial)
      rw [if_neg (by simp), Submodule.mem_bot] at h1
      simpa using h1
    subst hc
    refine ⟨?_, rfl⟩
    have heven := h.even a₀ j₀ b₀ (by rw [if_pos rfl]; exact top_ne_bot)
    rw [Int.even_iff] at heven
    rcases lt_trichotomy γ (a₀ + 2 * j₀) with hlt | heq | hgt
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, a₀ + 2 * j₀ - γ = 2 * (m + 1) :=
        ⟨((a₀ + 2 * j₀ - γ) / 2 - 1).toNat, by omega⟩
      obtain ⟨v, -, hv⟩ := (h.bijOn (m + 1) (a₀ - 4 * (m + 1)) j₀ (b₀ + 2 * (m + 1))
        (by push_cast; omega)).surjOn (a := 1) (by
          rw [if_pos (by push_cast; simp)]
          trivial)
      rw [hpow] at hv
      exact absurd hv.symm one_ne_zero
    · exact heq
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, γ - (a₀ + 2 * j₀) = 2 * (m + 1) :=
        ⟨((γ - (a₀ + 2 * j₀)) / 2 - 1).toNat, by omega⟩
      exact absurd ((h.bijOn (m + 1) a₀ j₀ b₀ (by push_cast; omega)).injOn (x₁ := 1) (x₂ := 0)
        (by rw [if_pos rfl]; trivial) (zero_mem _) (by rw [hpow]; rfl)) one_ne_zero
  · rintro ⟨rfl, rfl⟩
    refine ⟨fun a j b hne => ?_, fun a j b v hv => ?_, fun m a j b hw => ?_⟩
    · by_cases h : (a, j, b) = (a₀, j₀, b₀)
      · simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        simp
      · exact absurd (if_neg h) hne
    · rw [zero_smul]
      exact zero_mem _
    · match m with
      | 0 =>
        rw [Nat.cast_zero, mul_zero, mul_zero, add_zero, sub_zero]
        exact Set.bijOn_id _
      | m + 1 =>
        have h1 : ∀ a b : ℤ, a + 2 * j ≠ a₀ + 2 * j₀ →
            (if (a, j, b) = (a₀, j₀, b₀) then (⊤ : Submodule ℚ ℚ) else ⊥) = ⊥ := fun a b hne =>
          if_neg fun h => hne (by simp only [Prod.mk.injEq] at h; rw [h.1, h.2.1])
        push_cast at hw
        rw [h1 _ _ (by omega), h1 _ _ (by push_cast; omega), hpow]
        simp

section Two

/-- Two lines of opposite weights in the Hochschild degree `j₀`. -/
def twoPart (j₀ a j b : ℤ) : Submodule ℚ (ℚ × ℚ) :=
  if (a, j, b) = (-2 - 2 * j₀, j₀, 2) then (⊤ : Submodule ℚ ℚ).prod ⊥
  else if (a, j, b) = (2 - 2 * j₀, j₀, 0) then (⊥ : Submodule ℚ ℚ).prod ⊤ else ⊥

/-- The operator that carries the first line to the second. -/
def twoMap : Module.End ℚ (ℚ × ℚ) :=
  LinearMap.inr ℚ ℚ ℚ ∘ₗ LinearMap.fst ℚ ℚ ℚ

theorem twoMap_sq (m : ℕ) : twoMap ^ (m + 2) = 0 := by
  rw [pow_add, show twoMap ^ 2 = 0 from LinearMap.ext fun v => by
    rw [pow_two]; simp [twoMap], mul_zero]

theorem twoPart_eq_bot {j₀ a j b : ℤ} (h1 : a + 2 * j ≠ -2) (h2 : a + 2 * j ≠ 2) :
    twoPart j₀ a j b = ⊥ := by
  rw [twoPart, if_neg, if_neg]
  · rintro h
    simp only [Prod.mk.injEq] at h
    omega
  · rintro h
    simp only [Prod.mk.injEq] at h
    omega

theorem bijOn_bot (f : ℚ × ℚ →ₗ[ℚ] ℚ × ℚ) :
    Set.BijOn f ((⊥ : Submodule ℚ (ℚ × ℚ)) : Set (ℚ × ℚ))
      ((⊥ : Submodule ℚ (ℚ × ℚ)) : Set (ℚ × ℚ)) := by
  simp [Submodule.bot_coe]

theorem twoPart_fst (j₀ : ℤ) :
    twoPart j₀ (-2 - 2 * j₀) j₀ 2 = (⊤ : Submodule ℚ ℚ).prod ⊥ :=
  if_pos rfl

theorem twoPart_snd (j₀ : ℤ) : twoPart j₀ (2 - 2 * j₀) j₀ 0 = (⊥ : Submodule ℚ ℚ).prod ⊤ := by
  rw [twoPart, if_neg (by simp), if_pos rfl]

theorem twoMap_eq_zero {j₀ a j b : ℤ} (h : (a, j, b) ≠ (-2 - 2 * j₀, j₀, 2)) {v : ℚ × ℚ}
    (hv : v ∈ twoPart j₀ a j b) : twoMap v = 0 := by
  have h1 : v.1 = 0 := by
    rw [twoPart, if_neg h] at hv
    split_ifs at hv
    · exact hv.1
    · rw [(Submodule.mem_bot ℚ).mp hv]
      rfl
  simp [twoMap, h1]

/-- Only the mean of the two weights is a centre, whatever the Hochschild degree. -/
theorem isLefschetz_two_iff (j₀ γ : ℤ) : IsLefschetz (twoPart j₀) γ twoMap ↔ γ = 0 := by
  constructor
  · intro h
    have h10 : ((1, 0) : ℚ × ℚ) ∈ twoPart j₀ (-2 - 2 * j₀) j₀ 2 := by
      rw [twoPart_fst]
      exact ⟨trivial, rfl⟩
    have hne : ((1, 0) : ℚ × ℚ) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
    have heven := h.even _ _ _ fun h0 => hne ((Submodule.mem_bot ℚ).mp (h0 ▸ h10))
    by_contra hγ
    rw [Int.even_iff] at heven
    rcases lt_or_gt_of_ne hγ with hlt | hgt
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, 2 - γ = 2 * (m + 2) := ⟨((2 - γ) / 2 - 2).toNat, by omega⟩
      obtain ⟨v, -, hv⟩ := (h.bijOn (m + 2) (2 - 2 * j₀ - 4 * (m + 2)) j₀ (2 * (m + 2))
        (by push_cast; omega)).surjOn (a := ((0, 1) : ℚ × ℚ)) (by
          rw [show 2 - 2 * j₀ - 4 * ((m : ℤ) + 2) + 4 * ((m + 2 : ℕ) : ℤ) = 2 - 2 * j₀ by
            push_cast; ring, show 2 * ((m : ℤ) + 2) - 2 * ((m + 2 : ℕ) : ℤ) = 0 by
            push_cast; ring, twoPart_snd]
          exact ⟨rfl, trivial⟩)
      rw [twoMap_sq] at hv
      exact one_ne_zero (congrArg Prod.snd hv).symm
    · obtain ⟨m, hm⟩ : ∃ m : ℕ, γ + 2 = 2 * (m + 2) := ⟨((γ + 2) / 2 - 2).toNat, by omega⟩
      exact hne ((h.bijOn (m + 2) (-2 - 2 * j₀) j₀ 2 (by push_cast; omega)).injOn h10
        (zero_mem _) (by rw [twoMap_sq]; rfl))
  · rintro rfl
    refine ⟨fun a j b hne => ?_, fun a j b v hv => ?_, fun m a j b hw => ?_⟩
    · by_contra hodd
      refine hne (twoPart_eq_bot ?_ ?_)
      · rintro h0
        exact hodd (by rw [h0]; decide)
      · rintro h0
        exact hodd (by rw [h0]; decide)
    · by_cases h1 : (a, j, b) = (-2 - 2 * j₀, j₀, 2)
      · simp only [Prod.mk.injEq] at h1
        obtain ⟨rfl, rfl, rfl⟩ := h1
        rw [show -2 - 2 * j + 4 = 2 - 2 * j by ring, sub_self, twoPart_snd]
        exact ⟨rfl, trivial⟩
      · rw [twoMap_eq_zero h1 hv]
        exact zero_mem _
    · match m with
      | 0 =>
        rw [Nat.cast_zero, mul_zero, mul_zero, add_zero, sub_zero]
        exact Set.bijOn_id _
      | 1 =>
        by_cases h1 : (a, j, b) = (-2 - 2 * j₀, j₀, 2)
        · simp only [Prod.mk.injEq] at h1
          obtain ⟨rfl, rfl, rfl⟩ := h1
          rw [Nat.cast_one, mul_one, mul_one, show -2 - 2 * j + 4 = 2 - 2 * j by ring, sub_self,
            twoPart_snd, twoPart_fst, pow_one]
          refine ⟨fun v _ => ⟨rfl, trivial⟩, fun v hv v' hv' h => Prod.ext (congrArg Prod.snd h)
            (hv.2.trans hv'.2.symm), fun v hv => ⟨(v.2, 0), ⟨trivial, rfl⟩, Prod.ext ?_ rfl⟩⟩
          exact hv.1.symm
        · have h2 : twoPart j₀ a j b = ⊥ := by
            rw [twoPart, if_neg h1, if_neg fun h => ?_]
            simp only [Prod.mk.injEq] at h
            omega
          have h3 : twoPart j₀ (a + 4 * (1 : ℕ)) j (b - 2 * (1 : ℕ)) = ⊥ := by
            rw [twoPart, if_neg fun h => ?_, if_neg fun h => h1 ?_]
            · simp only [Prod.mk.injEq] at h ⊢
              omega
            · simp only [Prod.mk.injEq] at h
              omega
          rw [h2, h3]
          exact bijOn_bot _
      | m + 2 =>
        rw [twoPart_eq_bot, twoPart_eq_bot]
        · exact bijOn_bot _
        all_goals push_cast at hw ⊢; omega

end Two

end

end Published3.Soergel.LefschetzSanity
