import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.Separation
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.SkewStable
import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Pairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation

/-!
# Skew derivations of the image of a symmetry

Let `T` be an endomorphism of the quantum group acting on `F_i`, on the `K γ`, on the kernel of
`∂_i` (the left skew derivation) and on the iterated q-commutator of `F_i` with `F_l` as Lusztig's
symmetry does. If a graded subspace `P` of that kernel is stable under the right skew derivations
and `N` is a graded subalgebra containing `θ_i` and the image of `P`, then the right skew derivation
of `l` maps the image of `P` into `N`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

lemma posHom_eq_posToPart (y : Pos D q) :
    posHom D q y = (posToPart D.rootLattice q y : QuantumGroup D.rootLattice q) :=
  AlgHom.congr_fun (φ₂ := ((positivePart D.rootLattice q).val).comp (posToPart D.rootLattice q))
    (Pos.hom_ext fun i => by simp [posToPart_theta, posGen]) y

/-- Two components with different group-like factors vanish separately. -/
lemma eq_zero_of_posHom_mul_K_add (i : I) {γ δ : I →₀ ℤ} (hne : γ ≠ δ) {u v : Pos D q}
    (h : posHom D q u * K γ + (K δ : QuantumGroup D.rootLattice q) * posHom D q v = 0) :
    u = 0 := by
  classical
  have e : posHom D q u * K γ =
      (K γ : QuantumGroup D.rootLattice q) * posHom D q (Pos.twist D q (-γ) u) := by
    rw [K_mul_posHom, Pos.twist_twist, add_neg_cancel, Pos.twist_zero]
  rw [e] at h
  have := eq_zero_of_sum_F_pow_K_posToPart D.rootLattice q i {(0, γ), (0, δ)}
    (fun p => if p.2 = γ then Pos.twist D q (-γ) u else v) ?_ (0, γ) (by simp)
  · simp only [if_true] at this
    simpa [Pos.twist_twist] using congrArg (Pos.twist D q γ) this
  · rw [Finset.sum_pair (by simp [hne])]
    simpa [← posHom_eq_posToPart, hne.symm] using h

variable (D q) in
/-- The twisted commutator `f_s` of `F_i` with `F_l`. -/
def iteratedF (i l : I) (s : ℕ) : QuantumGroup D.rootLattice q :=
  negHom D q (Pos.rev D q ((Pos.qComm D q i ^ s) (theta D q l)))

lemma qComm_pow_theta_mem {i l : I} (h : l ≠ i) (s : ℕ) :
    (Pos.qComm D q i ^ s) (theta D q l) ∈
      Pos.degreePart D q (single i (s : ℤ) + single l 1) :=
  (Pos.qComm_pow_theta h s).2

lemma iteratedF_succ {i l : I} (h : l ≠ i) (s : ℕ) :
    iteratedF D q i l (s + 1) = iteratedF D q i l s * F i -
      ((q ^ D.form (single i 1) (single i (s : ℤ) + single l 1) : kˣ) : k) •
        (F i * iteratedF D q i l s) := by
  rw [iteratedF, iteratedF, pow_succ', Module.End.mul_apply, Pos.qComm_apply,
    Pos.twist_of_mem (qComm_pow_theta_mem h s)]
  simp

lemma K_mul_iteratedF {i l : I} (h : l ≠ i) (γ : I →₀ ℤ) (s : ℕ) :
    (K γ : QuantumGroup D.rootLattice q) * iteratedF D q i l s =
      ((q ^ (-D.form γ (single i (s : ℤ) + single l 1)) : kˣ) : k) •
        (iteratedF D q i l s * K γ) := by
  rw [iteratedF, K_mul_negHom, Pos.twist_of_mem (Pos.rev_mem (qComm_pow_theta_mem h s)), map_smul,
    smul_mul_assoc, map_neg, LinearMap.neg_apply]

variable (D q) in
/-- The elements `F_i ^ p posHom y K_γ` with `y ∈ P`, `γ = α_l + (s - p) α_i`. -/
def leadingSpace (P : Submodule k (Pos D q)) (i l : I) (s : ℕ) :
    Submodule k (QuantumGroup D.rootLattice q) :=
  ⨆ p : ℕ, P.map (LinearMap.mulRight k (K (single l 1 + ((s : ℤ) - p) • single i 1)) ∘ₗ
    LinearMap.mulLeft k (F i ^ p) ∘ₗ (posHom D q).toLinearMap)

lemma mem_leadingSpace {P : Submodule k (Pos D q)} {i l : I} {s : ℕ} (p : ℕ) {γ : I →₀ ℤ}
    (hγ : γ = single l 1 + ((s : ℤ) - p) • single i 1) {y : Pos D q} (hy : y ∈ P) :
    F i ^ p * posHom D q y * K γ ∈ leadingSpace D q P i l s :=
  Submodule.mem_iSup_of_mem p ⟨y, hy, by subst hγ; rfl⟩

lemma leftDeriv_pow_rightDeriv (i m : I) : ∀ (s : ℕ) (y : Pos D q),
    (Pos.leftDeriv D q i ^ s) (Pos.rightDeriv D q m y) =
      Pos.rightDeriv D q m ((Pos.leftDeriv D q i ^ s) y)
  | 0, _ => by simp
  | s + 1, y => by
    rw [pow_succ, Module.End.mul_apply, Pos.leftDeriv_rightDeriv, leftDeriv_pow_rightDeriv i m s,
      Module.End.mul_apply]

/-- The commutator of an element of the kernel of `∂_i` with `f_s`. -/
lemma exists_commutator_iteratedF {P : Submodule k (Pos D q)} {i l : I} (hl : l ≠ i)
    (hker : ∀ x ∈ P, Pos.leftDeriv D q i x = 0) (hstab : ∀ m, ∀ x ∈ P, Pos.rightDeriv D q m x ∈ P) :
    ∀ s : ℕ, ∃ c : k, ∀ x ∈ P,
      posHom D q x * iteratedF D q i l s - iteratedF D q i l s * posHom D q x -
        c • (K (-(single l 1 + (s : ℤ) • single i 1)) *
          posHom D q ((Pos.leftDeriv D q i ^ s) (Pos.leftDeriv D q l x))) ∈
        leadingSpace D q P i l s := by
  classical
  have hcomm : ∀ (m : I) (x : Pos D q), posHom D q x * F m - F m * posHom D q x =
      (((q ^ D.d m : kˣ) : k) - ((q ^ D.d m : kˣ)⁻¹ : kˣ))⁻¹ •
        (posHom D q (Pos.rightDeriv D q m x) * K (single m 1) -
          K (-single m 1) * posHom D q (Pos.leftDeriv D q m x)) := by
    intro m x
    rw [F_mul_posHom]
    module
  intro s
  induction s with
  | zero =>
    refine ⟨-(((q ^ D.d l : kˣ) : k) - ((q ^ D.d l : kˣ)⁻¹ : kˣ))⁻¹, fun x hx => ?_⟩
    have e : iteratedF D q i l 0 = F l := by simp [iteratedF]
    rw [e, hcomm]
    simp only [Nat.cast_zero, zero_smul, add_zero, pow_zero, Module.End.one_apply, smul_sub,
      neg_smul, sub_neg_eq_add, sub_add_cancel]
    refine Submodule.smul_mem _ _ ?_
    simpa using mem_leadingSpace (D := D) (q := q) (i := i) (s := 0) (γ := single l 1) 0
      (by simp) (hstab l x hx)
  | succ s ih =>
    obtain ⟨c, hc⟩ := ih
    set κ := (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ with hκ
    set t := ((q ^ D.form (single i 1) (single i (s : ℤ) + single l 1) : kˣ) : k) with ht
    set K' : QuantumGroup D.rootLattice q := K (-(single l 1 + (s : ℤ) • single i 1)) with hK'
    set K₁ : QuantumGroup D.rootLattice q := K (single i 1) with hK₁
    refine ⟨-(c * κ), fun x hx => ?_⟩
    have hR := hstab i x hx
    have hxi : posHom D q x * F i - F i * posHom D q x =
        κ • (posHom D q (Pos.rightDeriv D q i x) * K₁) := by
      rw [hcomm, hker x hx, map_zero, mul_zero, sub_zero]
    have hKf : t • (K₁ * iteratedF D q i l s) = iteratedF D q i l s * K₁ := by
      rw [hK₁, K_mul_iteratedF hl, smul_smul, ht, ← Units.val_mul, ← zpow_add, add_neg_cancel,
        zpow_zero, Units.val_one, one_smul]
    have hK'F : t • (F i * K') = K' * F i := by
      rw [hK', K_mul_F, ht, rootLattice_exponent]
      congr 3
      rw [map_neg, LinearMap.neg_apply, neg_neg, D.form_comm]
      congr 1
      simp [add_comm]
    obtain ⟨a, ha, ea⟩ : ∃ a ∈ leadingSpace D q P i l s,
        posHom D q x * iteratedF D q i l s - iteratedF D q i l s * posHom D q x =
          a + c • (K' * posHom D q ((Pos.leftDeriv D q i ^ s) (Pos.leftDeriv D q l x))) :=
      ⟨_, hc x hx, by simp [hK']⟩
    obtain ⟨a', ha', ea'⟩ : ∃ a' ∈ leadingSpace D q P i l s,
        posHom D q (Pos.rightDeriv D q i x) * iteratedF D q i l s -
            iteratedF D q i l s * posHom D q (Pos.rightDeriv D q i x) =
          a' + c • (K' * posHom D q (Pos.rightDeriv D q i
            ((Pos.leftDeriv D q i ^ s) (Pos.leftDeriv D q l x)))) := by
      refine ⟨_, hc _ hR, ?_⟩
      rw [← leftDeriv_pow_rightDeriv, ← Pos.leftDeriv_rightDeriv, hK']
      simp
    have hstep : ∀ z ∈ leadingSpace D q P i l s,
        z * F i - t • (F i * z) ∈ leadingSpace D q P i l (s + 1) ∧
          z * K₁ ∈ leadingSpace D q P i l (s + 1) := by
      intro z hz
      induction hz using Submodule.iSup_induction' with
      | mem p z hz =>
        obtain ⟨y, hy, rfl⟩ := hz
        simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
          AlgHom.toLinearMap_apply]
        set γ : I →₀ ℤ := single l 1 + ((s : ℤ) - p) • single i 1 with hγ
        have hγ' : γ + single i 1 = single l 1 + (((s + 1 : ℕ) : ℤ) - p) • single i 1 := by
          rw [hγ, add_assoc, add_right_inj]
          push_cast
          module
        refine ⟨sub_mem ?_ (Submodule.smul_mem _ t ?_), ?_⟩
        · have hyF : posHom D q y * F i =
              F i * posHom D q y + κ • (posHom D q (Pos.rightDeriv D q i y) * K₁) := by
            have := hcomm i y
            rw [hker y hy, map_zero, mul_zero, sub_zero, sub_eq_iff_eq_add'] at this
            exact this
          rw [mul_assoc, K_mul_F, mul_smul_comm, ← mul_assoc, mul_assoc (F i ^ p) _ (F i), hyF]
          refine Submodule.smul_mem _ _ ?_
          rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, ← mul_assoc (F i ^ p) (F i),
            ← pow_succ, ← mul_assoc (F i ^ p), mul_assoc _ K₁, hK₁, K_mul_K, add_comm (single i 1)]
          exact add_mem (mem_leadingSpace (p + 1) (by rw [hγ]; push_cast; module) hy)
            (Submodule.smul_mem _ _ (mem_leadingSpace p hγ' (hstab i y hy)))
        · rw [← mul_assoc, ← mul_assoc, ← pow_succ']
          exact mem_leadingSpace (p + 1) (by rw [hγ]; push_cast; module) hy
        · rw [hK₁, mul_assoc, K_mul_K]
          exact mem_leadingSpace p hγ' hy
      | zero => simp
      | add u v _ _ hu hv =>
        refine ⟨?_, by rw [add_mul]; exact add_mem hu.2 hv.2⟩
        convert add_mem hu.1 hv.1 using 1
        rw [add_mul, mul_add, smul_add]
        abel
    set d := (Pos.leftDeriv D q i ^ s) (Pos.leftDeriv D q l x) with hd
    have hDF : posHom D q d * F i - F i * posHom D q d =
        κ • (posHom D q (Pos.rightDeriv D q i d) * K₁ -
          K (-single i 1) * posHom D q (Pos.leftDeriv D q i d)) := hcomm i d
    have hnext : (K (-(single l 1 + ((s + 1 : ℕ) : ℤ) • single i 1)) :
        QuantumGroup D.rootLattice q) = K' * K (-single i 1) := by
      rw [hK', K_mul_K]
      congr 1
      push_cast
      module
    rw [pow_succ' (Pos.leftDeriv D q i), Module.End.mul_apply, ← hd, hnext]
    set f := iteratedF D q i l s
    have key : posHom D q x * iteratedF D q i l (s + 1) -
          iteratedF D q i l (s + 1) * posHom D q x -
        -(c * κ) • (K' * K (-single i 1) * posHom D q (Pos.leftDeriv D q i d)) =
        (a * F i - t • (F i * a)) - κ • (a' * K₁) := by
      rw [iteratedF_succ hl, ← ht]
      have e1 : posHom D q x * (f * F i - t • (F i * f)) - (f * F i - t • (F i * f)) *
          posHom D q x =
          ((posHom D q x * f - f * posHom D q x) * F i -
              t • (F i * (posHom D q x * f - f * posHom D q x))) +
            (f * (posHom D q x * F i - F i * posHom D q x) -
              t • ((posHom D q x * F i - F i * posHom D q x) * f)) := by
        simp only [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, mul_assoc]
        abel
      have e2 : f * (posHom D q x * F i - F i * posHom D q x) -
            t • ((posHom D q x * F i - F i * posHom D q x) * f) =
          -(κ • ((posHom D q (Pos.rightDeriv D q i x) * f -
            f * posHom D q (Pos.rightDeriv D q i x)) * K₁)) := by
        rw [hxi, smul_mul_assoc, mul_smul_comm, smul_comm t κ,
          show t • (posHom D q (Pos.rightDeriv D q i x) * K₁ * f) =
            posHom D q (Pos.rightDeriv D q i x) * f * K₁ by
            rw [mul_assoc, ← mul_smul_comm, hKf, mul_assoc],
          ← smul_sub, ← smul_neg, sub_mul, neg_sub, mul_assoc f]
      have e3 : t • (F i * (K' * posHom D q d)) = K' * (F i * posHom D q d) := by
        rw [← mul_assoc, ← smul_mul_assoc, hK'F, mul_assoc]
      rw [e1, e2, ea, ea']
      have e4 : K' * (posHom D q d * F i) - K' * (F i * posHom D q d) =
          κ • (K' * (posHom D q (Pos.rightDeriv D q i d) * K₁) -
            K' * (K (-single i 1) * posHom D q (Pos.leftDeriv D q i d))) := by
        rw [← mul_sub, hDF, mul_smul_comm, mul_sub]
      simp only [add_mul, mul_add, smul_add, smul_mul_assoc, mul_smul_comm, smul_comm t c, e3,
        mul_assoc, smul_sub, neg_smul, mul_smul] at e4 ⊢
      rw [← sub_eq_zero] at e4 ⊢
      have := congrArg (fun z => c • z) e4
      simp only [smul_sub, smul_zero] at this
      rw [← this]
      module
    rw [key]
    exact sub_mem (hstep a ha).1 (Submodule.smul_mem _ _ (hstep a' ha').2)

/-- The kernel of `∂_i` is sent into itself by `∂_i ^ n ∂_l` when `n = -a i l`. -/
lemma leftDeriv_pow_leftDeriv_eq_zero {i l : I} (hl : l ≠ i) {x : Pos D q}
    (hx : Pos.leftDeriv D q i x = 0) :
    Pos.leftDeriv D q i
      ((Pos.leftDeriv D q i ^ (-D.a i l).toNat) (Pos.leftDeriv D q l x)) = 0 := by
  have h := Pos.quantumSerre_leftDeriv (D := D) (q := q) hl.symm
  rw [D.quantumSerre_op, MulOpposite.op_eq_zero_iff] at h
  rw [smul_eq_zero] at h
  have h0 := LinearMap.congr_fun (h.resolve_left (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))) x
  have hr : (1 - D.a i l).toNat = (-D.a i l).toNat + 1 := by
    have := D.a_nonpos hl.symm; omega
  simp only [CartanDatum.quantumSerre, LinearMap.sum_apply, hr, LinearMap.smul_apply,
    Module.End.mul_apply, LinearMap.zero_apply] at h0
  rw [Finset.sum_eq_single 0 (fun s _ hs => ?_) (fun h => by simp at h)] at h0
  · simpa [pow_succ', Module.End.mul_apply] using h0
  · obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs
    rw [pow_succ (Pos.leftDeriv D q i), Module.End.mul_apply, hx]
    simp

lemma K_neg_mul_E_pow (i : I) : ∀ p : ℕ, ∃ c : k,
    ((K (-single i 1) : QuantumGroup D.rootLattice q) * E i) ^ p =
      c • (E i ^ p * K (-((p : ℤ) • single i 1)))
  | 0 => ⟨1, by simp⟩
  | p + 1 => by
    obtain ⟨c, hc⟩ := K_neg_mul_E_pow i p
    obtain ⟨u, hu⟩ : ∃ u : k, (K (-((p + 1 : ℕ) : ℤ) • single i 1) : QuantumGroup D.rootLattice q) *
        E i = u • (E i * K (-((p + 1 : ℕ) : ℤ) • single i 1)) :=
      ⟨_, K_mul_E _ _⟩
    refine ⟨c * u, ?_⟩
    rw [pow_succ, hc, smul_mul_assoc, mul_assoc, ← mul_assoc (K _), K_mul_K,
      show -((p : ℤ) • single i 1) + -single i (1 : ℤ) = -((p + 1 : ℕ) : ℤ) • single i 1 by
        push_cast; module,
      hu, mul_smul_comm, smul_smul, ← mul_assoc, ← pow_succ, neg_smul]

variable (T : QuantumGroup D.rootLattice q →ₐ[k] QuantumGroup D.rootLattice q)

/-- The right skew derivation of `l` maps the image of `P` into `N`. -/
theorem rightDeriv_image_mem {i : I}
    (hTF : T (F i) = -(K (-single i 1) * E i))
    (hTK : ∀ γ, T (K γ) = K (D.simpleReflection i γ))
    (hTker : ∀ x, Pos.leftDeriv D q i x = 0 →
      ∃ y, Pos.rightDeriv D q i y = 0 ∧ T (posHom D q x) = posHom D q y)
    (hTf : ∀ l, l ≠ i → ∃ c : k, c ≠ 0 ∧ T (iteratedF D q i l (-D.a i l).toNat) = c • F l)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    {P : Submodule k (Pos D q)} (hker : ∀ x ∈ P, Pos.leftDeriv D q i x = 0)
    (hstab : ∀ m, ∀ x ∈ P, Pos.rightDeriv D q m x ∈ P)
    {N : Subalgebra k (Pos D q)} (hNgr : ∀ η, ∀ x ∈ N, Pos.degreeProj D q η x ∈ N)
    (hi : theta D q i ∈ N) (himage : ∀ x ∈ P, ∀ y, T (posHom D q x) = posHom D q y → y ∈ N)
    (l : I) {x y : Pos D q} (hx : x ∈ P) (hy : T (posHom D q x) = posHom D q y) :
    Pos.rightDeriv D q l y ∈ N := by
  classical
  rcases eq_or_ne l i with rfl | hl
  · obtain ⟨y', hy', e⟩ := hTker x (hker x hx)
    rw [posHom_injective (hy.symm.trans e), hy']
    exact N.zero_mem
  set n := (-D.a i l).toNat with hn
  have hna : (n : ℤ) = -D.a i l := by have := D.a_nonpos hl.symm; omega
  obtain ⟨c, hc⟩ := exists_commutator_iteratedF hl hker hstab n
  obtain ⟨u, hu0, hu⟩ := hTf l hl
  obtain ⟨z, -, hz⟩ := hTker _ (leftDeriv_pow_leftDeriv_eq_zero hl (hker x hx))
  have hsl : D.simpleReflection i (single l 1) = single l 1 + (n : ℤ) • single i 1 := by
    rw [D.simpleReflection_eq_sub_single, D.rootLattice_coroot_single, one_mul, hna,
      smul_single, smul_eq_mul, mul_one, sub_eq_add_neg, single_neg]
  have hsi := D.simpleReflection_single_self i
  -- the image of the leading part
  have hA : ∀ a ∈ leadingSpace D q P i l n, ∃ b ∈ N, T a = posHom D q b * K (single l 1) := by
    intro a ha
    induction ha using Submodule.iSup_induction' with
    | mem p a ha =>
      obtain ⟨w, hw, rfl⟩ := ha
      obtain ⟨w', -, hw'⟩ := hTker w (hker w hw)
      obtain ⟨e, he⟩ := K_neg_mul_E_pow (D := D) (q := q) i p
      refine ⟨((-1) ^ p * e) • (theta D q i ^ p * Pos.twist D q (-((p : ℤ) • single i 1)) w'),
        N.smul_mem (N.mul_mem (N.pow_mem hi p)
          (Pos.twist_mem_of_graded (S := N.toSubmodule) hNgr (himage w hw w' hw') _)) _, ?_⟩
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        AlgHom.toLinearMap_apply, map_mul, map_pow, hTF, hTK, hw',
        show -(K (-single i 1) * E i) = (-1 : k) • (K (-single i 1) * E i :
          QuantumGroup D.rootLattice q) by rw [neg_one_smul], smul_pow, he, map_smul,
        smul_mul_assoc, smul_smul]
      congr 1
      rw [mul_assoc (E i ^ p), K_mul_posHom, ← mul_assoc (E i ^ p), mul_assoc _ (K _), K_mul_K,
        posHom_theta]
      congr 2
      rw [map_add, map_smul, hsl, hsi]
      module
    | zero => exact ⟨0, N.zero_mem, by simp⟩
    | add a a' _ _ ha ha' =>
      obtain ⟨b, hb, e⟩ := ha
      obtain ⟨b', hb', e'⟩ := ha'
      exact ⟨b + b', N.add_mem hb hb', by rw [map_add, e, e', map_add, add_mul]⟩
  obtain ⟨b, hb, hTa⟩ := hA _ (hc x hx)
  rw [← hn] at hu hz
  simp only [map_sub, map_mul, map_smul, hy, hTK] at hTa
  rw [hu, hz] at hTa
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub] at hTa
  set κ := (((q ^ D.d l : kˣ) : k) - ((q ^ D.d l : kˣ)⁻¹ : kˣ))⁻¹ with hκ
  have hκ0 : κ ≠ 0 := by
    refine inv_ne_zero fun h => ?_
    have hd := D.d_pos l
    refine hq (2 * D.d l) (by omega) (Units.ext ?_)
    rw [sub_eq_zero] at h
    rw [two_mul, pow_add, Units.val_mul, Units.val_one]
    nth_rw 2 [h]
    simp
  have hK : D.simpleReflection i (-(single l 1 + (n : ℤ) • single i 1)) = -single l 1 := by
    rw [map_neg, map_add, map_smul, hsl, hsi]
    module
  have hcom : posHom D q y * F l - F l * posHom D q y =
      κ • (posHom D q (Pos.rightDeriv D q l y) * K (single l 1) -
        K (-single l 1) * posHom D q (Pos.leftDeriv D q l y)) := by
    rw [F_mul_posHom, ← hκ]
    module
  rw [hK, hcom, smul_smul] at hTa
  have hzero : posHom D q ((u * κ) • Pos.rightDeriv D q l y - b) * K (single l 1) +
      (K (-single l 1) : QuantumGroup D.rootLattice q) *
        posHom D q (-((u * κ) • Pos.leftDeriv D q l y) - c • z) = 0 := by
    rw [← sub_eq_zero] at hTa
    rw [← hTa]
    simp only [map_sub, map_neg, map_smul, sub_mul, mul_sub, mul_neg, smul_mul_assoc,
      mul_smul_comm, smul_sub]
    abel
  have h2 := eq_zero_of_posHom_mul_K_add i (fun e => ?_) hzero
  · rw [sub_eq_zero] at h2
    rw [← h2] at hb
    have := N.smul_mem hb (u * κ)⁻¹
    rwa [smul_smul, inv_mul_cancel₀ (mul_ne_zero hu0 hκ0), one_smul] at this
  · have := congrArg (fun z : I →₀ ℤ => z l) e
    simp at this

end Canon.QuantumGroup

end
