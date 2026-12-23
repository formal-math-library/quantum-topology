import Canon.RingTheory.HopfAlgebra.Dieudonne.Connected
import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.WittVector.Teichmuller

noncomputable section

universe u v

open CategoryTheory TensorProduct Coalgebra WithConv TruncatedWittVector HopfAlgebra

namespace DieudonneConnectedSanity

section Witt

variable (p : ℕ) [Fact p.Prime] (κ : Type u) [Field κ]

/-- `V : Wtκ_{n+1} → Wtκ_n` kills `a_1`; a Verschiebung defined as the inclusion (or with the shift
at the other end) would not.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem verschiebungHom_X_zero (n : ℕ) :
    CoordRing.verschiebungHom p κ n (MvPolynomial.X 0) = 0 :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ 0

/-- `V : Wtκ_{n+1} → Wtκ_n` shifts `a_{p^{i+1}} ↦ a_{p^i}`; the zero map or an unshifted map fails.
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem verschiebungHom_X_succ (n : ℕ) (i : Fin n) :
    CoordRing.verschiebungHom p κ n (MvPolynomial.X i.succ) = MvPolynomial.X i :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ i.succ

/-- The inclusion `Wtκ_n → Wtκ_{n+1}` sends `a_{p^i}` to `a_{p^i}` (not to `0`, not shifted).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem restrictHom_X (n : ℕ) (i : Fin n) :
    CoordRing.restrictHom p κ n (MvPolynomial.X i) = MvPolynomial.X i.castSucc :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ i

/-- `F_{Wt}` raises each coordinate to the `p`-th power (the identity would fail).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem frobeniusHom_X [CharP κ p] (n : ℕ) (i : Fin n) :
    CoordRing.frobeniusHom p κ n (MvPolynomial.X i) = MvPolynomial.X i ^ p :=
  CoordRing.bialgHomOfWitt_X p κ _ _ _ i

variable [CharP κ p] [PerfectRing κ p]

theorem iterate_frobeniusEquiv_symm_teichmuller (n : ℕ) (c : κ) :
    (⇑(WittVector.frobeniusEquiv p κ).symm)^[n] (WittVector.teichmuller p (c ^ p ^ n)) =
      WittVector.teichmuller p c := by
  induction n generalizing c with
  | zero => simp only [WittVector.frobeniusEquiv_symm_apply, pow_zero, pow_one,
    Function.iterate_zero, id_eq]
  | succ n ih =>
    have hstep : (WittVector.frobeniusEquiv p κ).symm (WittVector.teichmuller p (c ^ p ^ (n + 1)))
        = WittVector.teichmuller p (c ^ p ^ n) := by
      rw [WittVector.frobeniusEquiv_symm_apply, WittVector.map_teichmuller]
      congr 1
      rw [RingEquiv.coe_toRingHom, pow_succ, pow_mul, ← frobenius_def,
        frobeniusEquiv_symm_apply_frobenius]
    rw [Function.iterate_succ_apply, hstep, ih]

/-- `[1]` is the identity of `Wtκ_n` (degenerate case; a sign flip `[−a]` fails).
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem wittSMul_one_X (n : ℕ) (i : Fin n) :
    CoordRing.wittSMul p κ n 1 (MvPolynomial.X i) = MvPolynomial.X i := by
  rw [CoordRing.wittSMul, Function.iterate_fixed (map_one _), CoordRing.wittMulHom,
    CoordRing.bialgHomOfWitt_X, map_one, one_mul]
  simp only [WittVector.extendByZero, WittVector.coeff_mk, Fin.is_lt, ↓reduceDIte, Fin.eta]
  rfl

/-- `[τ(c^{p^n})](a_1) = c · a_1` on `Wtκ_{n+1}` (the source's `λ^{p^{1+i-n}}` at `i = 0`); an
action without the twist `φ^{-(n-1)}`, or twisted the wrong way, gives `c^{p^{2n}}` or
`c^{p^n}` instead.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem wittSMul_teichmuller_X_zero (n : ℕ) (c : κ) :
    CoordRing.wittSMul p κ (n + 1) (WittVector.teichmuller p (c ^ p ^ n)) (MvPolynomial.X 0) =
      MvPolynomial.C c * MvPolynomial.X 0 := by
  rw [CoordRing.wittSMul, Nat.add_sub_cancel, iterate_frobeniusEquiv_symm_teichmuller,
    CoordRing.wittMulHom, CoordRing.bialgHomOfWitt_X]
  simp only [WittVector.map_teichmuller, WittVector.extendByZero, Order.lt_add_one_iff,
    Fin.coe_ofNat_eq_mod, Nat.zero_mod, WittVector.mul_coeff_zero,
    WittVector.teichmuller_coeff_zero, WittVector.coeff_mk, lt_add_iff_pos_left, zero_le,
    ↓reduceDIte, Fin.zero_eta]
  rfl

end Witt

section Level

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] {H : Type v} [CommRing H] [Bialgebra κ H]

/-- `DM(H)ₙ → DM(H)ₘ` along `g` is precomposition `f ↦ f ∘ g` (the zero map fails).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem precomp_apply {m k : ℕ} (g : CoordRing p m κ →ₐc[κ] CoordRing p k κ)
    (f : DieudonneLevel p κ H k) (x : CoordRing p m κ) :
    (Additive.toMul (DieudonneLevel.precomp p κ H g f)).ofConv x =
      (Additive.toMul f).ofConv (g x) := rfl

/-- Functoriality along the identity of `H` is the identity of `DM(H)ₙ` (degenerate case; a map
that is not postcomposition, such as the zero map, fails).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem map_id (n : ℕ) :
    DieudonneLevel.map p κ H (BialgHom.id κ H) n = AddMonoidHom.id _ := rfl

/-- `ρ_H` is well defined on `DM(H) = ⋃ DM(H)ₙ`: it commutes with `DM(H)ₙ ⊆ DM(H)ₙ₊₁` (fails for a
zero transition, or a `V` not shifting to `a_{p^n} ↦ a_{p^{n-1}}`).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem rho_transition {n : ℕ} (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneLevel.rho (DieudonneLevel.transition p κ H (n + 1) f) = DieudonneLevel.rho f := by
  show (Additive.toMul f).ofConv (CoordRing.verschiebungHom p κ (n + 1)
    (MvPolynomial.X (Fin.last (n + 1)))) = (Additive.toMul f).ofConv (MvPolynomial.X (Fin.last n))
  rw [← Fin.succ_last, verschiebungHom_X_succ]

/-- `V(f(a_{p^{n+1}})) = f(a_{p^n})` (the source's formula for `V`; fails for `V = 0`).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem rho_verschiebung {n : ℕ} (f : DieudonneLevel p κ H (n + 2)) :
    DieudonneLevel.rho (DieudonneLevel.verschiebung p κ H (n + 1) f) =
      (Additive.toMul f).ofConv (MvPolynomial.X (Fin.last n).castSucc) := by
  show (Additive.toMul f).ofConv (CoordRing.restrictHom p κ (n + 1)
    (MvPolynomial.X (Fin.last n))) = _
  rw [restrictHom_X]

/-- `ρ_H(F x) = ρ_H(x)^p` (fails for `F` the identity or zero).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem rho_frobenius [CharP κ p] {n : ℕ} (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneLevel.rho (DieudonneLevel.frobenius p κ H (n + 1) f) = DieudonneLevel.rho f ^ p := by
  show (Additive.toMul f).ofConv (CoordRing.frobeniusHom p κ (n + 1)
    (MvPolynomial.X (Fin.last n))) = (Additive.toMul f).ofConv (MvPolynomial.X (Fin.last n)) ^ p
  rw [frobeniusHom_X]
  exact map_pow _ _ _

/-- Functoriality is postcomposition: `ρ_{H'}(φ_* x) = φ(ρ_H x)` (fails for the zero map).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem rho_map {H' : Type v} [CommRing H'] [Bialgebra κ H'] (φ : H →ₐc[κ] H') {n : ℕ}
    (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneLevel.rho (DieudonneLevel.map p κ H φ (n + 1) f) = φ (DieudonneLevel.rho f) := rfl

/-- Negation on `DM(H)₁` is precomposition with the antipode `[-1]` of `Wtκ_1 = κ[a_1]` (`a_1`
primitive): `ρ_H(-f) = -ρ_H(f)` (fails for a negation that is the identity or zero).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem rho_neg (f : DieudonneLevel p κ H (0 + 1)) :
    DieudonneLevel.rho (-f) = -DieudonneLevel.rho f := by
  show (Additive.toMul f).ofConv (CoordRing.wittMulHom p κ 1 (-1) (MvPolynomial.X (Fin.last 0))) =
    -(Additive.toMul f).ofConv (MvPolynomial.X (Fin.last 0))
  have h0 : ∀ w : WittVector p (CoordRing p 1 κ), (-w).coeff (Fin.last 0 : ℕ) =
      -w.coeff (Fin.last 0 : ℕ) := fun w => by
    show (-w).coeff 0 = -w.coeff 0
    rw [← WittVector.constantCoeff_apply, map_neg, WittVector.constantCoeff_apply]
  rw [CoordRing.wittMulHom, CoordRing.bialgHomOfWitt_X, map_neg, map_one, neg_one_mul, h0]
  erw [map_neg]
  simp only [WittVector.extendByZero, WittVector.coeff_mk, Fin.is_lt, ↓reduceDIte, Fin.eta]

/-- `ρ_H(0) = 0`: the zero of `DM(H)` is the counit map, not the unit `1 ∈ H` (degenerate case).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem rho_zero {n : ℕ} : DieudonneLevel.rho (0 : DieudonneLevel p κ H (n + 1)) = 0 := by
  show algebraMap κ H (CoordRing.counit p (n + 1) κ (MvPolynomial.X (Fin.last n))) = 0
  rw [show CoordRing.counit p (n + 1) κ (MvPolynomial.X (Fin.last n)) = 0 from
    MvPolynomial.aeval_X _ _, map_zero]

/-- The identity of `Wtκ_{n+1}` is the universal element: `ρ(id) = a_{p^n}` (not `a_1`).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem rho_id (n : ℕ) :
    DieudonneLevel.rho (Additive.ofMul (toConv (BialgHom.id κ (CoordRing p (n + 1) κ))) :
      DieudonneLevel p κ (CoordRing p (n + 1) κ) (n + 1)) = MvPolynomial.X (Fin.last n) := rfl

theorem rho_mem_ker {n : ℕ} (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneLevel.rho f ∈ RingHom.ker (Bialgebra.counitAlgHom κ H) := by
  rw [RingHom.mem_ker, Bialgebra.counitAlgHom_apply, DieudonneLevel.rho]
  erw [CoalgHomClass.counit_comp_apply]
  exact MvPolynomial.aeval_X _ _

/-- `ρ_H` descends to `DM(H)/F DM(H)`: `ρ_H(F x) = ρ_H(x)^p ∈ m_H²`.
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem toCotangent_frobenius [CharP κ p] {n : ℕ} (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneLevel.toCotangent (DieudonneLevel.frobenius p κ H (n + 1) f) = 0 := by
  rw [DieudonneLevel.toCotangent, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Ideal.toCotangent_eq_zero]
  show DieudonneLevel.rho _ ∈ _
  rw [rho_frobenius]
  exact Ideal.pow_le_pow_right (Fact.out : p.Prime).two_le (Ideal.pow_mem_pow (rho_mem_ker f) p)

/-- The class of `a_1 = ρ(id)` in `m/m²` of `Wtκ_1 = κ[a_1]` is nonzero (fails for the zero map).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem toCotangent_id_ne_zero :
    DieudonneLevel.toCotangent (Additive.ofMul (toConv (BialgHom.id κ (CoordRing p 1 κ))) :
      DieudonneLevel p κ (CoordRing p 1 κ) (0 + 1)) ≠ 0 := by
  rw [Ne, DieudonneLevel.toCotangent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Ideal.toCotangent_eq_zero, sq]
  change (MvPolynomial.X 0 : CoordRing p 1 κ) ∉ _
  intro h
  let ψ : CoordRing p 1 κ →ₐ[κ] DualNumber κ := MvPolynomial.aeval fun _ => DualNumber.eps
  have hfst : (TrivSqZeroExt.fstHom κ κ κ).comp ψ =
      Bialgebra.counitAlgHom κ (CoordRing p 1 κ) := MvPolynomial.algHom_ext fun i =>
    (congrArg TrivSqZeroExt.fst (MvPolynomial.aeval_X (R := κ)
      (fun _ => (DualNumber.eps : DualNumber κ)) i)).trans
      (MvPolynomial.aeval_X (R := κ) (S₁ := κ) (fun _ => 0) i).symm
  have h0 : ∀ a ∈ RingHom.ker (Bialgebra.counitAlgHom κ (CoordRing p 1 κ)), (ψ a).fst = 0 :=
    fun a ha => (AlgHom.congr_fun hfst a).trans ha
  have hle : RingHom.ker (Bialgebra.counitAlgHom κ (CoordRing p 1 κ)) *
      RingHom.ker (Bialgebra.counitAlgHom κ (CoordRing p 1 κ)) ≤ RingHom.ker ψ :=
    Ideal.mul_le.mpr fun a ha b hb => by
      rw [RingHom.mem_ker]
      ext
      · simp only [map_mul, TrivSqZeroExt.fst_mul, h0 a ha, h0 b hb, mul_zero,
          TrivSqZeroExt.fst_zero]
      · simp only [map_mul, TrivSqZeroExt.snd_mul, h0 a ha, smul_eq_mul, zero_mul, h0 b hb,
          MulOpposite.op_zero, zero_smul, add_zero, TrivSqZeroExt.snd_zero]
  have h1 : TrivSqZeroExt.snd (ψ (MvPolynomial.X 0)) = 1 :=
    (congrArg TrivSqZeroExt.snd (MvPolynomial.aeval_X (R := κ)
      (fun _ => (DualNumber.eps : DualNumber κ)) 0)).trans DualNumber.snd_eps
  have h2 := congrArg TrivSqZeroExt.snd ((RingHom.mem_ker (f := ψ)).mp (hle h))
  exact one_ne_zero (h1.symm.trans (h2.trans TrivSqZeroExt.snd_zero))

variable [CharP κ p] [PerfectRing κ p]

/-- `[1]` acts on `DM(H)ₙ` as the identity (degenerate case).
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem level_wittSMul_one {n : ℕ} (f : DieudonneLevel p κ H n) :
    DieudonneLevel.wittSMul p κ H n 1 f = f := by
  have hid : CoordRing.wittSMul p κ n 1 = BialgHom.id κ (CoordRing p n κ) :=
    BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun i => wittSMul_one_X p κ n i
  rw [DieudonneLevel.wittSMul, hid]
  rfl

/-- `τ(c^{p^n})` acts on `DM(H)ₙ₊₁` through `a_1 ↦ c a_1` (the source's normalisation of the
Teichmüller action, read on the coordinate `a_1`); fails for the untwisted Witt multiplication.
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem level_wittSMul_teichmuller {n : ℕ} (c : κ) (f : DieudonneLevel p κ H (n + 1)) :
    (Additive.toMul (DieudonneLevel.wittSMul p κ H (n + 1)
        (WittVector.teichmuller p (c ^ p ^ n)) f)).ofConv (MvPolynomial.X 0) =
      algebraMap κ H c * (Additive.toMul f).ofConv (MvPolynomial.X 0) := by
  show (Additive.toMul f).ofConv (CoordRing.wittSMul p κ (n + 1)
    (WittVector.teichmuller p (c ^ p ^ n)) (MvPolynomial.X 0)) = _
  rw [wittSMul_teichmuller_X_zero]
  exact (map_mul _ _ _).trans (congrArg (· * _) (AlgHomClass.commutes _ c))

/-- The `W(κ)`-module `DM(H)ₙ₊₁`: `τ(c^{p^n}) • f` sends `a_1` to `c · f(a_1)` (the instance `•`;
an action twisted by an extra Frobenius gives `c^p`).
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem level_smul_teichmuller_X_zero {n : ℕ} (c : κ) (f : DieudonneLevel p κ H (n + 1)) :
    (Additive.toMul (WittVector.teichmuller p (c ^ p ^ n) • f)).ofConv (MvPolynomial.X 0) =
      algebraMap κ H c * (Additive.toMul f).ofConv (MvPolynomial.X 0) :=
  level_wittSMul_teichmuller c f

theorem teichmuller_mul_coeff {R : Type u} [CommRing R] (r : R) (w : WittVector p R) (n : ℕ) :
    (WittVector.teichmuller p r * w).coeff n = r ^ p ^ n * w.coeff n := by
  have hf : WittVector.IsPoly₂ p fun {R} [CommRing R] y x =>
      WittVector.teichmuller p (y.coeff 0) * x := by
    refine WittVector.IsPoly₂.comp (hh := WittVector.mulIsPoly₂)
      (hf := ⟨⟨fun n => if n = 0 then MvPolynomial.X 0 else 0, ?_⟩⟩)
      (hg := WittVector.idIsPolyI' p)
    intro R _ y
    funext n
    rcases n with _ | n
    · simp only [WittVector.teichmuller_coeff_zero, ↓reduceIte, MvPolynomial.aeval_X]
    · simp only [lt_add_iff_pos_left, Order.lt_add_one_iff, zero_le,
        WittVector.teichmuller_coeff_pos, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        ↓reduceIte, map_zero]
  have hg : WittVector.IsPoly₂ p fun {R} [CommRing R] y x =>
      WittVector.mk p (fun i => y.coeff 0 ^ p ^ i * x.coeff i) := by
    refine ⟨⟨fun n => MvPolynomial.X (0, 0) ^ p ^ n * MvPolynomial.X (1, n), ?_⟩⟩
    intro R _ y x
    funext n
    simp only [WittVector.coeff_mk, WittVector.peval, Fin.isValue, map_mul, map_pow,
      MvPolynomial.aeval_X, Function.uncurry_apply_pair, Matrix.cons_val', Matrix.cons_val_fin_one,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  have key := WittVector.IsPoly₂.ext hf hg (fun R _ y x n => by
    rw [map_mul, WittVector.ghostComponent_teichmuller, WittVector.ghostComponent_apply,
      WittVector.ghostComponent_apply, aeval_wittPolynomial, aeval_wittPolynomial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [WittVector.coeff_mk, mul_pow, ← pow_mul, ← pow_add, Nat.add_sub_cancel' hi]
    ring) R (WittVector.teichmuller p r) w
  simpa only [WittVector.teichmuller_coeff_zero, WittVector.coeff_mk] using
    congrArg (fun w => w.coeff n) key

/-- The source's normalisation of the Teichmüller action, read through `ρ_H` with the
instance `•`: `ρ_H(τ(c) • f) = c ρ_H(f)` (fails for an action twisted by a power of Frobenius).
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem rho_teichmuller_smul {n : ℕ} (c : κ) (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneLevel.rho (WittVector.teichmuller p c • f) =
      algebraMap κ H c * DieudonneLevel.rho f := by
  have hit : ∀ (k : ℕ) (d : κ), (⇑(WittVector.frobeniusEquiv p κ).symm)^[k]
      (WittVector.teichmuller p d) = WittVector.teichmuller p
        ((⇑(_root_.frobeniusEquiv κ p).symm)^[k] d) ∧
      ((⇑(_root_.frobeniusEquiv κ p).symm)^[k] d) ^ p ^ k = d := by
    intro k
    induction k with
    | zero => exact fun d => ⟨rfl, pow_one d⟩
    | succ k ih =>
      intro d
      have h1 : (WittVector.frobeniusEquiv p κ).symm (WittVector.teichmuller p d) =
          WittVector.teichmuller p ((_root_.frobeniusEquiv κ p).symm d) := by
        rw [WittVector.frobeniusEquiv_symm_apply, WittVector.map_teichmuller]
        rfl
      refine ⟨by rw [Function.iterate_succ_apply, h1, (ih _).1]; rfl, ?_⟩
      rw [Function.iterate_succ_apply, pow_succ, pow_mul, (ih _).2, ← frobenius_def,
        frobenius_apply_frobeniusEquiv_symm]
  show (Additive.toMul f).ofConv (CoordRing.wittMulHom p κ (n + 1)
    ((⇑(WittVector.frobeniusEquiv p κ).symm)^[n + 1 - 1] (WittVector.teichmuller p c))
      (MvPolynomial.X (Fin.last n))) = _
  rw [Nat.add_sub_cancel, (hit n c).1, CoordRing.wittMulHom, CoordRing.bialgHomOfWitt_X,
    WittVector.map_teichmuller, teichmuller_mul_coeff, ← map_pow, Fin.val_last, (hit n c).2]
  simp only [WittVector.extendByZero, WittVector.coeff_mk, lt_add_one, ↓reduceDIte]
  exact (map_mul _ _ _).trans (congrArg (· * (Additive.toMul f).ofConv
    (MvPolynomial.X (Fin.last n))) (AlgHomClass.commutes (Additive.toMul f).ofConv c))

end Level

section Colimit

variable {p : ℕ} [Fact p.Prime] {κ : Type u} [Field κ] {H : Type v} [CommRing H] [Bialgebra κ H]

/-- Functoriality on `DM(H)` is levelwise: `φ_*(of n f) = of n (φ ∘ f)` (fails for the zero map).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem module_map_of {H' : Type v} [CommRing H'] [Bialgebra κ H'] (φ : H →ₐc[κ] H') (n : ℕ)
    (f : DieudonneLevel p κ H n) :
    DieudonneModule.map p κ H φ (DieudonneModule.of p κ H n f) =
      DieudonneModule.of p κ H' n (DieudonneLevel.map p κ H φ n f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- `F` on `DM(H)` is levelwise: `F(of n f) = of n (F f)` (fails for the zero map).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem module_frobenius_of [CharP κ p] (n : ℕ) (f : DieudonneLevel p κ H n) :
    DieudonneModule.frobenius p κ H (DieudonneModule.of p κ H n f) =
      DieudonneModule.of p κ H n (DieudonneLevel.frobenius p κ H n f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- `V` on `DM(H)` restricts to `V : DM(H)ₙ₊₁ → DM(H)ₙ`: `V(of (n+1) f) = of n (V f)` (fails for
the zero map, or for `V` not the restriction along `Wtκ_n → Wtκ_{n+1}`).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem module_verschiebung_of (n : ℕ) (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneModule.verschiebung p κ H (DieudonneModule.of p κ H (n + 1) f) =
      DieudonneModule.of p κ H n (DieudonneLevel.verschiebung p κ H n f) := by
  have hV : (CoordRing.verschiebungHom p κ (n + 1)).comp (CoordRing.restrictHom p κ (n + 1)) =
      (CoordRing.restrictHom p κ n).comp (CoordRing.verschiebungHom p κ n) :=
    BialgHom.coe_toAlgHom_injective <| MvPolynomial.algHom_ext fun j => by
      show CoordRing.verschiebungHom p κ (n + 1)
          (CoordRing.restrictHom p κ (n + 1) (MvPolynomial.X j)) =
        CoordRing.restrictHom p κ n (CoordRing.verschiebungHom p κ n (MvPolynomial.X j))
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [restrictHom_X, Fin.castSucc_zero, verschiebungHom_X_zero, verschiebungHom_X_zero,
          map_zero]
      · rw [restrictHom_X, ← Fin.succ_castSucc, verschiebungHom_X_succ, verschiebungHom_X_succ,
          restrictHom_X]
  have hpc : ∀ {a b c : ℕ} (g : CoordRing p a κ →ₐc[κ] CoordRing p b κ)
      (h : CoordRing p b κ →ₐc[κ] CoordRing p c κ) (y : DieudonneLevel p κ H c),
      DieudonneLevel.precomp p κ H g (DieudonneLevel.precomp p κ H h y) =
        DieudonneLevel.precomp p κ H (h.comp g) y := fun _ _ _ => rfl
  have h1 : DieudonneModule.verschiebung p κ H (DieudonneModule.of p κ H (n + 1) f) =
      DieudonneModule.of p κ H (n + 1) (DieudonneLevel.precomp p κ H
        (CoordRing.restrictHom p κ (n + 1))
          (DieudonneLevel.precomp p κ H (CoordRing.verschiebungHom p κ (n + 1)) f)) :=
    AddCommGroup.DirectLimit.lift_of _ _ _ _ _
  have h2 : DieudonneModule.of p κ H n (DieudonneLevel.verschiebung p κ H n f) =
      DieudonneModule.of p κ H (n + 1)
        (DieudonneLevel.transition p κ H n (DieudonneLevel.verschiebung p κ H n f)) := by
    rw [DieudonneModule.of, DieudonneModule.of, ← AddCommGroup.DirectLimit.of_f (Nat.le_succ n),
      DieudonneLevel.transitionLE, Nat.leRec_succ', AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply]
  rw [h1, h2, hpc, hV]
  exact congrArg (DieudonneModule.of p κ H (n + 1)) (hpc _ _ f).symm

/-- `DM(Wtκ_1)` is not zero: the identity of `Wtκ_1` survives in the colimit, detected by
`ρ : DM(H) → m_H/m_H²` (fails for a trivial colimit or a zero descent of `ρ`).
Catalogue: ht-con-functoriality-of-the-dieudonn-module-and-the-induced-frobeni. -/
theorem of_id_ne_zero :
    DieudonneModule.of p κ (CoordRing p 1 κ) (0 + 1)
      (Additive.ofMul (toConv (BialgHom.id κ (CoordRing p 1 κ)))) ≠ 0 := by
  intro h
  have h1 : DieudonneModule.toCotangent p κ (CoordRing p 1 κ) (DieudonneModule.of p κ
      (CoordRing p 1 κ) (0 + 1) (Additive.ofMul (toConv (BialgHom.id κ (CoordRing p 1 κ))))) =
      DieudonneLevel.toCotangent (Additive.ofMul (toConv (BialgHom.id κ (CoordRing p 1 κ))) :
        DieudonneLevel p κ (CoordRing p 1 κ) (0 + 1)) :=
    AddCommGroup.DirectLimit.lift_of _ _ _ _ _
  rw [h, map_zero] at h1
  exact toCotangent_id_ne_zero h1.symm

/-- The `W(κ)`-module `DM(H)` is the levelwise one: `a • of n f = of n (a • f)` (the instance `•`).
Catalogue: ht-con-w-module-structure-on-the-witt-hopf-algebra-and-on-dieudonn. -/
theorem module_smul_of [CharP κ p] [PerfectRing κ p] (a : WittVector p κ) (n : ℕ)
    (f : DieudonneLevel p κ H n) :
    a • DieudonneModule.of p κ H n f = DieudonneModule.of p κ H n (a • f) :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

theorem directedSystem_transitionLE :
    DirectedSystem (DieudonneLevel p κ H) fun _ _ h =>
      (DieudonneLevel.transitionLE p κ H h).toNatLinearMap := by
  have hself : ∀ {n : ℕ} (h : n ≤ n) (y : DieudonneLevel p κ H n),
      DieudonneLevel.transitionLE p κ H h y = y := fun h y => by
    unfold DieudonneLevel.transitionLE
    rw [Nat.leRec_self]
    rfl
  have hsucc : ∀ {n m : ℕ} (h : n ≤ m) (h' : n ≤ m + 1) (y : DieudonneLevel p κ H n),
      DieudonneLevel.transitionLE p κ H h' y =
        DieudonneLevel.transition p κ H m (DieudonneLevel.transitionLE p κ H h y) :=
    fun h h' y => by
      unfold DieudonneLevel.transitionLE
      rw [Nat.leRec_succ _ _ h]
      rfl
  refine ⟨fun i y => hself le_rfl y, fun k j i hij hjk y => ?_⟩
  show DieudonneLevel.transitionLE p κ H hjk (DieudonneLevel.transitionLE p κ H hij y) =
    DieudonneLevel.transitionLE p κ H (hij.trans hjk) y
  induction k, hjk using Nat.le_induction with
  | base => rw [hself]
  | succ k hk ih => rw [hsucc hk, hsucc (hij.trans hk), ih]

/-- `ρ_H : DM(H) → H` is `ρ_H` on `DM(H)ₙ₊₁`: `ρ_H(of (n+1) f) = f(a_{p^n})` (fails for `ρ_H = 0`,
or for a descent that reads `f` at `a_{p^{n+1}}` after the inclusion without the shift of `V`).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem module_rho_of (n : ℕ) (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneModule.rho p κ H (DieudonneModule.of p κ H (n + 1) f) = DieudonneLevel.rho f := by
  have := directedSystem_transitionLE (p := p) (κ := κ) (H := H)
  unfold DieudonneModule.rho DieudonneModule.of AddCommGroup.DirectLimit.of
  dsimp only
  erw [Module.DirectLimit.linearEquiv_of]
  exact rho_transition f

/-- `ρ_H(0) = 0` on `DM(H)`: the zero of `DM(H)` is the counit map, not the unit (degenerate case).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem module_rho_zero : DieudonneModule.rho p κ H 0 = 0 := by
  rw [← map_zero (DieudonneModule.of p κ H (0 + 1)), module_rho_of]
  exact rho_zero

/-- `ρ_H : DM(H) → m_H/m_H²` is the level map on `DM(H)ₙ₊₁` (fails for the zero map).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem module_toCotangent_of (n : ℕ) (f : DieudonneLevel p κ H (n + 1)) :
    DieudonneModule.toCotangent p κ H (DieudonneModule.of p κ H (n + 1) f) =
      DieudonneLevel.toCotangent f :=
  AddCommGroup.DirectLimit.lift_of _ _ _ _ _

/-- `ρ_H : DM(H)/F DM(H) → m_H/m_H²` (semilinear along `a ↦ a₀`, into `m_H/m_H²` with Mathlib's
`κ`-module structure) is `ρ_H` on representatives (fails for the zero map).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem quotFrobeniusToCotangent_mk [CharP κ p] [PerfectRing κ p] (x : DieudonneModule p κ H) :
    DieudonneModule.quotFrobeniusToCotangent p κ H (QuotientAddGroup.mk x) =
      DieudonneModule.toCotangent p κ H x := rfl

/-- `ρ_H : DM(H)/F DM(H) → m_H/m_H²` (semilinear along `a ↦ a₀`) does not vanish on the class of
the identity of `Wtκ_1` (fails for the zero map).
Catalogue: ht-con-the-non-additive-inclusion-of-the-dieudonn-module-and-its-in. -/
theorem quotFrobeniusToCotangent_of_id_ne_zero [CharP κ p] [PerfectRing κ p] :
    DieudonneModule.quotFrobeniusToCotangent p κ (CoordRing p 1 κ)
      (QuotientAddGroup.mk (DieudonneModule.of p κ (CoordRing p 1 κ) (0 + 1)
        (Additive.ofMul (toConv (BialgHom.id κ (CoordRing p 1 κ)))))) ≠ 0 := by
  rw [quotFrobeniusToCotangent_mk, module_toCotangent_of]
  exact toCotangent_id_ne_zero

end Colimit

section Box

open CommCocommBialgCat

variable {κ : Type u} [Field κ] (T : ConnectedBoxMonoidal κ)

/-- The braiding of `⊠` is symmetric: its inverse at `(a, b)` is the braiding at `(b, a)` (fails
without the symmetry law).
Catalogue: ht-con-nonunital-symmetric-monoidal-structure-on-connected-hopf-alg. -/
theorem braiding_inv_app (a b : ConnectedHopfCat.{u, u} κ) :
    (T.braiding.inv.app a).app b = (T.braiding.hom.app b).app a := by
  rw [← cancel_epi ((T.braiding.hom.app a).app b), T.symmetry]
  simp only [Functor.flip_obj_obj, Iso.hom_inv_id_app_app]

/-- `μₙ(f, g) = ιₙ ≫ (f ⊠ g)` with `f ⊠ g` computed in either order (fails if a braiding is inserted
after `ιₙ`).
Catalogue: ht-con-induced-pairing-on-dieudonn-modules-of-the-hopf-algebra-tens. -/
theorem pairing_eq_swap {W H H' : ConnectedHopfCat.{u, u} κ} (ι : W ⟶ (T.tensor.obj W).obj W)
    (f : W ⟶ H) (g : W ⟶ H') :
    T.pairing ι f g = ι ≫ (T.tensor.obj W).map g ≫ (T.tensor.map f).app H' := by
  rw [ConnectedBoxMonoidal.pairing, NatTrans.naturality]

/-- The pairings commute with precomposition along a map `V : W' → W` of the diagonals (the square
of Construction 1.3.26).
Catalogue: ht-con-induced-pairing-on-dieudonn-modules-of-the-hopf-algebra-tens. -/
theorem pairing_precomp {W' W H H' : ConnectedHopfCat.{u, u} κ} (V : W' ⟶ W)
    (ι' : W' ⟶ (T.tensor.obj W').obj W') (ι : W ⟶ (T.tensor.obj W).obj W)
    (hι : ι' ≫ (T.tensor.map V).app W' ≫ (T.tensor.obj W).map V = V ≫ ι)
    (f : W ⟶ H) (g : W ⟶ H') :
    T.pairing ι' (V ≫ f) (V ≫ g) = V ≫ T.pairing ι f g := by
  simp only [ConnectedBoxMonoidal.pairing, Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← NatTrans.naturality_assoc (T.tensor.map f) V, reassoc_of% hι]

end Box

section Bilinear

variable {κ : Type u} [Field κ] {H H' H'' : Type v} [CommRing H] [Bialgebra κ H] [CommRing H']
  [Bialgebra κ H'] [CommRing H''] [Bialgebra κ H'']

/-- Leibniz rule in the first variable on a primitive `y`: `μ(xx' ⊗ y) = μ(x ⊗ y)ε(x') +
ε(x)μ(x' ⊗ y)` (fails without the multiplicativity in the first variable).
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
theorem bilinearHom_mul_tmul_prim (μ : Bialgebra.BilinearHom κ H H' H'') (x x' : H) {y : H'}
    (hy : comul (R := κ) y = y ⊗ₜ[κ] 1 + 1 ⊗ₜ[κ] y) :
    μ.toCoalgHom ((x * x') ⊗ₜ y) = μ.toCoalgHom (x ⊗ₜ y) * algebraMap κ H'' (counit x') +
      algebraMap κ H'' (counit x) * μ.toCoalgHom (x' ⊗ₜ y) := by
  rw [μ.map_mul_tmul, hy]
  simp only [tmul_add, map_add, tensorTensorTensorComm_tmul, map_tmul, LinearMap.coe_coe,
    μ.map_tmul_one, LinearMap.mul'_apply]

/-- `μ̄(x ⊗ [y]) = μ(x ⊗ y)` (fails for the zero map).
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
theorem primCotangent_tmul (μ : Bialgebra.BilinearHom κ H H' H'') (x : Bialgebra.primitives κ H)
    (y : RingHom.ker (Bialgebra.counitAlgHom κ H')) :
    (μ.primCotangent (x ⊗ₜ Ideal.toCotangent _ y) : H'') = μ.toCoalgHom (x.1 ⊗ₜ y.1) := rfl

/-- Postcomposition with `ψ` is `ψ ∘ μ` on `x ⊗ y` (fails for the zero map).
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
theorem postcomp_tmul {K : Type v} [CommRing K] [Bialgebra κ K] (ψ : H'' →ₐc[κ] K)
    (μ : Bialgebra.BilinearHom κ H H' H'') (x : H) (y : H') :
    (μ.postcomp ψ).toCoalgHom (x ⊗ₜ y) = ψ (μ.toCoalgHom (x ⊗ₜ y)) := rfl

/-- Precomposition with `f, g` is `μ ∘ (f ⊗ g)` on `x ⊗ y` (fails for a swapped or zero map).
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
theorem precomp_tmul {H₀ H₀' : Type v} [CommRing H₀] [Bialgebra κ H₀] [CommRing H₀']
    [Bialgebra κ H₀'] (f : H₀ →ₐc[κ] H) (g : H₀' →ₐc[κ] H') (μ : Bialgebra.BilinearHom κ H H' H'')
    (x : H₀) (y : H₀') :
    (μ.precomp f g).toCoalgHom (x ⊗ₜ y) = μ.toCoalgHom (f x ⊗ₜ g y) := rfl

/-- Postcomposition along the identity bialgebra map is the identity (degenerate case).
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
theorem postcomp_id (μ : Bialgebra.BilinearHom κ H H' H'') :
    μ.postcomp (BialgHom.id κ H'') = μ := rfl

variable (κ) in
/-- Multiplication `κ ⊗ κ → κ` on the trivial Hopf algebra is a bilinear map of Hopf algebras. Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
def unitBilinearHom : Bialgebra.BilinearHom κ κ κ κ where
  toCoalgHom := (Coalgebra.TensorProduct.lid κ κ).toCoalgHom
  map_one_tmul y := by
    simp only [CoalgEquiv.toCoalgHom_eq_coe, CoalgHom.coe_coe, Coalgebra.TensorProduct.lid_tmul,
      smul_eq_mul, one_mul, Algebra.algebraMap_self, CommSemiring.counit_apply, RingHom.id_apply]
  map_tmul_one x := by
    simp only [CoalgEquiv.toCoalgHom_eq_coe, CoalgHom.coe_coe, Coalgebra.TensorProduct.lid_tmul,
      smul_eq_mul, mul_one, Algebra.algebraMap_self, CommSemiring.counit_apply, RingHom.id_apply]
  map_mul_tmul x x' y := by
    simp only [CoalgEquiv.toCoalgHom_eq_coe, CoalgHom.coe_coe, Coalgebra.TensorProduct.lid_tmul,
      smul_eq_mul, mul_comm, mul_left_comm, show comul (R := κ) y = 1 ⊗ₜ[κ] y from rfl,
      tensorTensorTensorComm_tmul, map_tmul, LinearMap.coe_coe, mul_one, LinearMap.mul'_apply]
  map_tmul_mul x y y' := by
    simp only [CoalgEquiv.toCoalgHom_eq_coe, CoalgHom.coe_coe, Coalgebra.TensorProduct.lid_tmul,
      smul_eq_mul, show comul (R := κ) x = 1 ⊗ₜ[κ] x from rfl, tensorTensorTensorComm_tmul,
      map_tmul, LinearMap.coe_coe, mul_comm, mul_one, LinearMap.mul'_apply, mul_left_comm]

/-- A bilinear map of Hopf algebras over `ℚ` exists: multiplication on the trivial Hopf algebra
(degenerate case; a structure with contradictory unit laws would have none).
Catalogue: ht-con-induced-map-on-primitives-and-cotangent-space-from-a-bilinea. -/
theorem nonempty_bilinearHom_rat : Nonempty (Bialgebra.BilinearHom ℚ ℚ ℚ ℚ) :=
  ⟨unitBilinearHom ℚ⟩

end Bilinear

end DieudonneConnectedSanity
