/-
The braid automorphisms of the Lie algebra of a Cartan datum of finite type.
-/
import Canon.Lemmas.QuantumGroup.SerreEnvelopingChevalley
import Canon.Lemmas.QuantumGroup.Classical.RootSpaces
import Canon.Lemmas.QuantumGroup.SymmetricPair.CorootSum
import Canon.Lemmas.Lie.PrimitiveTensors
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Classical.Torus

/-!
# The braid automorphisms of `𝔤`

For a Cartan datum of finite type the classical braid operators of `U(𝔤)` preserve `𝔤`, which
embeds in `U(𝔤)`, and so give automorphisms `t_i` of `𝔤`: the limits at `q = 1` of Lusztig's `T_i`.

* `QuantumGroup.CartanDatum.braidLieEquiv`, `.braidLieWord`: `t_i` and the composite along a word.
* `QuantumGroup.CartanDatum.braidLieWord_mem_rootSpace`: the root space of `γ` goes to that of
  its image under the product of the word.
* `QuantumGroup.CartanDatum.braidLieWord_map_chevalley`, `.braidLieWord_map_perm`,
  `.braidLieWord_torusAut`: the compatibility with the Chevalley involution, with the
  automorphisms of the diagram and with the torus.
-/

noncomputable section

open Finsupp Canon.SerreAlgebra

namespace QuantumGroup.CartanDatum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {I : Type*} [DecidableEq I] (C : CartanDatum I)

/-- Two Lie homomorphisms out of `𝔤` that agree on the `E i` and the `F i` are equal. -/
theorem lieHom_ext_serre {L : Type*} [LieRing L] [LieAlgebra ℂ L] {φ ψ : Matrix.ToLieAlgebra ℂ
    C.cartan →ₗ⁅ℂ⁆ L}
    (hE : ∀ i, φ (CartanMatrix.serreE C.cartan i) = ψ (CartanMatrix.serreE C.cartan i))
    (hF : ∀ i, φ (CartanMatrix.serreF C.cartan i) = ψ (CartanMatrix.serreF C.cartan i)) :
    φ = ψ := by
  let S : LieSubalgebra ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    { LinearMap.eqLocus φ.toLinearMap ψ.toLinearMap with
      lie_mem' := fun {a b} ha hb => by
        change φ ⁅a, b⁆ = ψ ⁅a, b⁆
        change φ a = ψ a at ha
        change φ b = ψ b at hb
        rw [LieHom.map_lie, LieHom.map_lie, ha, hb] }
  exact LieHom.ext fun x => eq_top_of_genE_genF_mem C.cartan S hE hF x

/-- The `E j` iterated by a bracket and then by the opposite one. -/
theorem iterate_lie_F_iterate_lie_E {i j : I} (hij : i ≠ j) :
    (fun z => ⁅CartanMatrix.serreF C.cartan i, z⁆)^[(-C.cartan i j).toNat]
        ((fun z => ⁅CartanMatrix.serreE C.cartan i, z⁆)^[(-C.cartan i j).toNat]
          (CartanMatrix.serreE C.cartan j)) =
      ((((-C.cartan i j).toNat.factorial : ℕ) : ℂ) ^ 2) • CartanMatrix.serreE C.cartan j := by
  set r := (-C.cartan i j).toNat with hrdef
  set E := LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (CartanMatrix.serreE C.cartan i) with
      hEdef
  set F := LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (CartanMatrix.serreF C.cartan i) with
      hFdef
  have hr : ((r : ℕ) : ℂ) = -(C.cartan i j : ℂ) := by
    have h0 := C.cartan_nonpos i j hij
    have h1 : (r : ℤ) = -C.cartan i j := Int.toNat_of_nonneg (by omega)
    exact_mod_cast h1
  have hpow : ∀ (x : Matrix.ToLieAlgebra ℂ C.cartan) (n : ℕ) (z : Matrix.ToLieAlgebra ℂ C.cartan),
      (fun y => ⁅x, y⁆)^[n] z = (LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) x ^ n) z := fun x
          n z => by
    rw [Module.End.pow_apply]; rfl
  have hEF : E * F - F * E = LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (CartanMatrix.serreH
      C.cartan i) := by
    have h := CartanMatrix.serre_lie_E_F C.cartan i i
    rw [if_pos rfl] at h
    rw [← h, LieHom.map_lie]
    rfl
  have hHE : LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (CartanMatrix.serreH C.cartan i) * E -
      E * LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (CartanMatrix.serreH C.cartan i) = (2 :
          ℂ) • E := by
    have h := CartanMatrix.serre_lie_H_E C.cartan i i
    rw [C.cartan_diag, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_ofNat] at h
    rw [hEdef, ← map_smul, ← h, LieHom.map_lie]
    rfl
  have hF0 : F (CartanMatrix.serreE C.cartan j) = 0 := by
    have h := CartanMatrix.serre_lie_E_F C.cartan j i
    rw [if_neg (Ne.symm hij)] at h
    rw [hFdef, LieAlgebra.ad_apply, ← lie_skew, h, neg_zero]
  have hH : LieAlgebra.ad ℂ (Matrix.ToLieAlgebra ℂ C.cartan) (CartanMatrix.serreH C.cartan i)
      (CartanMatrix.serreE C.cartan j) = (-(r : ℂ)) • CartanMatrix.serreE C.cartan j := by
    rw [LieAlgebra.ad_apply, CartanMatrix.serre_lie_H_E, hr, neg_neg, Int.cast_smul_eq_zsmul]
  rw [hpow, hpow, ← hEdef, ← hFdef]
  have hstr : ∀ s, s < r →
      F (((s + 1).factorial : ℂ)⁻¹ • (E ^ (s + 1)) (CartanMatrix.serreE C.cartan j)) =
        ((r - s : ℕ) : ℂ) • ((s.factorial : ℂ)⁻¹ • (E ^ s) (CartanMatrix.serreE C.cartan j)) := by
    intro s hs
    have hs1 : ((s : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero s
    have hs2 : (s.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero s)
    rw [map_smul, Classical.sl2_lower_pow_succ_apply E F _ hEF hHE _ _ hF0 hH, smul_smul,
      smul_smul, Nat.cast_sub hs.le, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    congr 1
    field_simp
    ring
  have h := Classical.sl2_string_pow_apply F
    (fun s => (s.factorial : ℂ)⁻¹ • (E ^ s) (CartanMatrix.serreE C.cartan j)) r hstr r r le_rfl
    le_rfl
  simp only [Nat.sub_self, zero_add, Nat.choose_self, mul_one, Nat.factorial_zero, Nat.cast_one,
    inv_one, one_smul, pow_zero, Module.End.one_apply] at h
  rw [map_smul] at h
  have hr0 : (r.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero r)
  rw [inv_smul_eq_iff₀ hr0] at h
  rw [h, smul_smul, sq]

/-- An automorphism of the Dynkin diagram permutes the generators compatibly with Serre's
relations. -/
theorem isSerreFamily_perm {π : Equiv.Perm I} (hπ : C.IsFormAutomorphism π) :
    IsSerreFamily C.cartan (Matrix.ToLieAlgebra ℂ C.cartan) (fun i => genH ℂ C.cartan (π i)) (fun i
        => genE ℂ C.cartan (π i))
      (fun i => genF ℂ C.cartan (π i)) := by
  have hs := isSerreFamily_gen (k := ℂ) (A := C.cartan)
  refine ⟨fun i j => hs.lie_H_H _ _, fun i => hs.lie_E_F_self _,
    fun i j h => hs.lie_E_F_ne _ _ fun e => h (π.injective e), fun i j => ?_, fun i j => ?_,
    fun i j => ?_, fun i j => ?_⟩
  · rw [hs.lie_H_E, hπ.cartan_apply]
  · rw [hs.lie_H_F, hπ.cartan_apply]
  · rw [← hπ.cartan_apply i j]; exact hs.serre_E _ _
  · rw [← hπ.cartan_apply i j]; exact hs.serre_F _ _

/-- The homomorphism of `𝔤` given by an automorphism of the Dynkin diagram. -/
def permLieHom {π : Equiv.Perm I} (hπ : C.IsFormAutomorphism π) :
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
  Canon.SerreAlgebra.lift (C.isSerreFamily_perm hπ)

/-- The values on the generators. -/
theorem permLieHom_gen {π : Equiv.Perm I} (hπ : C.IsFormAutomorphism π) (i : I) :
    C.permLieHom hπ (CartanMatrix.serreH C.cartan i) = CartanMatrix.serreH C.cartan (π i) ∧
      C.permLieHom hπ (CartanMatrix.serreE C.cartan i) = CartanMatrix.serreE C.cartan (π i) ∧
        C.permLieHom hπ (CartanMatrix.serreF C.cartan i) = CartanMatrix.serreF C.cartan (π i) :=
  lift_gen (C.isSerreFamily_perm hπ) i

/-- The Chevalley involution `E i ↦ -F i`, `F i ↦ -E i`, `H i ↦ -H i` of `𝔤`. -/
def chevalleyLieHom :
    Matrix.ToLieAlgebra ℂ C.cartan →ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
  chevalley C.toOther ℂ

/-- The values on the generators. -/
theorem chevalleyLieHom_gen (i : I) :
    C.chevalleyLieHom (CartanMatrix.serreH C.cartan i) = -CartanMatrix.serreH C.cartan i ∧
      C.chevalleyLieHom (CartanMatrix.serreE C.cartan i) = -CartanMatrix.serreF C.cartan i ∧
        C.chevalleyLieHom (CartanMatrix.serreF C.cartan i) = -CartanMatrix.serreE C.cartan i :=
  chevalley_gen (D := C.toOther) (k := ℂ) i

/-- The Chevalley involution squares to the identity. -/
theorem chevalleyLieHom_chevalleyLieHom (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.chevalleyLieHom (C.chevalleyLieHom x) = x :=
  chevalley_chevalley (D := C.toOther) (k := ℂ) x

variable [Fintype I] (hC : C.IsFiniteType)

include hC in
/-- `𝔤` embeds in `U(𝔤)`. -/
theorem ι_injective : Function.Injective (Enveloping.ι C) := by
  have := C.finiteDimensional_lieAlgebra hC
  have : LieAlgebra.IsKilling ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    Canon.SerreAlgebra.isKilling (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)
  exact UniversalEnvelopingAlgebra.ι_injective_of_isKilling ℂ (Matrix.ToLieAlgebra ℂ C.cartan)

include hC in
/-- The classical braid operator of `U(𝔤)` and the automorphism of `𝔤` that it induces. -/
theorem exists_braidAlgEquiv_braidLieEquiv (i : I) :
    ∃ (T : C.Enveloping ≃ₐ[ℂ] C.Enveloping) 
      (t : Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ x : FreeAlgebra ℂ (I ⊕ I ⊕ I ⊕ I),
        FreeAlgebra.lift ℂ (Sum.elim (Enveloping.e C) (Sum.elim (Enveloping.f C)
            (Sum.elim (fun _ => 1) fun _ => 1))) (braidSubst ℂ 1 C i x) =
          T (FreeAlgebra.lift ℂ (Sum.elim (Enveloping.e C) (Sum.elim (Enveloping.f C)
            (Sum.elim (fun _ => 1) fun _ => 1))) x)) ∧
      (∀ j, T (Enveloping.h C j) = Enveloping.h C j - C.cartan j i • Enveloping.h C i) ∧
      ∀ x, Enveloping.ι C (t x) = T (Enveloping.ι C x) := by
  obtain ⟨T, hsubst, hT, -, hL⟩ :=
    (Enveloping.isChevalleyFamily C).exists_braid (Enveloping.adjoin_generators C) i
  have hmem : ∀ (g x : Matrix.ToLieAlgebra ℂ C.cartan), Enveloping.ι C g * Enveloping.ι C x -
      Enveloping.ι C x *
      Enveloping.ι C g ∈ LinearMap.range (Enveloping.ι C) := fun g x =>
    ⟨⁅g, x⁆, Enveloping.ι_lie C g x⟩
  have hrange := hL (LinearMap.range (Enveloping.ι C))
    (by rintro _ ⟨x, rfl⟩; exact hmem _ x) (by rintro _ ⟨x, rfl⟩; exact hmem _ x)
  choose f hf using fun x => (hrange _ (LinearMap.mem_range_self (Enveloping.ι C) x)).1
  choose g hg using fun x => (hrange _ (LinearMap.mem_range_self (Enveloping.ι C) x)).2
  have hinj := C.ι_injective hC
  exact ⟨T,
    { toFun := f
      map_add' := fun x y => hinj (by simp [hf])
      map_smul' := fun c x => hinj (by simp [hf])
      map_lie' := fun {x y} => hinj (by
        rw [hf, Enveloping.ι_lie, Enveloping.ι_lie, map_sub, map_mul, map_mul, hf, hf])
      invFun := g
      left_inv := fun x => hinj (by simp [hg, hf])
      right_inv := fun x => hinj (by simp [hg, hf]) }, hsubst, hT, hf⟩

/-- The classical braid operator of `U(𝔤)`. -/
def braidAlgEquiv (i : I) : C.Enveloping ≃ₐ[ℂ] C.Enveloping :=
  (C.exists_braidAlgEquiv_braidLieEquiv hC i).choose

/-- The automorphism `t_i` of `𝔤`. -/
def braidLieEquiv (i : I) :
    Matrix.ToLieAlgebra ℂ C.cartan ≃ₗ⁅ℂ⁆ Matrix.ToLieAlgebra ℂ C.cartan :=
  (C.exists_braidAlgEquiv_braidLieEquiv hC i).choose_spec.choose

/-- The operator of `U(𝔤)` is the substitution of the braid operator at `v = 1`. -/
theorem lift_braidSubst_eq_braidAlgEquiv (i : I) (x : FreeAlgebra ℂ (I ⊕ I ⊕ I ⊕ I)) :
    FreeAlgebra.lift ℂ (Sum.elim (Enveloping.e C) (Sum.elim (Enveloping.f C)
        (Sum.elim (fun _ => 1) fun _ => 1))) (braidSubst ℂ 1 C i x) =
      C.braidAlgEquiv hC i (FreeAlgebra.lift ℂ (Sum.elim (Enveloping.e C)
        (Sum.elim (Enveloping.f C) (Sum.elim (fun _ => 1) fun _ => 1))) x) :=
  (C.exists_braidAlgEquiv_braidLieEquiv hC i).choose_spec.choose_spec.1 x

/-- `t_i` is the restriction of the operator of `U(𝔤)`. -/
theorem ι_braidLieEquiv (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    Enveloping.ι C (C.braidLieEquiv hC i x) = C.braidAlgEquiv hC i (Enveloping.ι C x) :=
  (C.exists_braidAlgEquiv_braidLieEquiv hC i).choose_spec.choose_spec.2.2 x

/-- `t_i (H j) = H j - a j i • H i`. -/
theorem braidLieEquiv_H (i j : I) :
    C.braidLieEquiv hC i (CartanMatrix.serreH C.cartan j) =
      CartanMatrix.serreH C.cartan j - C.cartan j i • CartanMatrix.serreH C.cartan i :=
  C.ι_injective hC <| by
    rw [C.ι_braidLieEquiv, map_sub, map_zsmul, ← Enveloping.h_eq, ← Enveloping.h_eq,
      braidAlgEquiv, (C.exists_braidAlgEquiv_braidLieEquiv hC i).choose_spec.choose_spec.2.1]

/-- `t_i (E i) = -F i`. -/
theorem braidLieEquiv_E_self (i : I) :
    C.braidLieEquiv hC i (CartanMatrix.serreE C.cartan i) = -CartanMatrix.serreF C.cartan i := by
  refine C.ι_injective hC ?_
  have h := C.lift_braidSubst_eq_braidAlgEquiv hC i (FreeAlgebra.ι ℂ (Sum.inl i))
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_true, map_neg,
    map_mul, mul_one] at h
  rw [C.ι_braidLieEquiv, map_neg, ← Enveloping.e_eq, ← Enveloping.f_eq, h]

/-- `t_i (F i) = -E i`. -/
theorem braidLieEquiv_F_self (i : I) :
    C.braidLieEquiv hC i (CartanMatrix.serreF C.cartan i) = -CartanMatrix.serreE C.cartan i := by
  refine C.ι_injective hC ?_
  have h := C.lift_braidSubst_eq_braidAlgEquiv hC i (FreeAlgebra.ι ℂ (Sum.inr (Sum.inl i)))
  simp only [braidSubst, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, if_true, map_neg,
    map_mul, one_mul] at h
  rw [C.ι_braidLieEquiv, map_neg, ← Enveloping.e_eq, ← Enveloping.f_eq, h]

omit [Fintype I] in
/-- An iterated commutator in `U(𝔤)` comes from the iterated bracket. -/
theorem ι_iterate_lie (x y : Matrix.ToLieAlgebra ℂ C.cartan) (n : ℕ) :
    Enveloping.ι C ((fun z => ⁅x, z⁆)^[n] y) =
      ((LinearMap.mulLeft ℂ (Enveloping.ι C x) - LinearMap.mulRight ℂ (Enveloping.ι C x)) ^ n)
        (Enveloping.ι C y) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', pow_succ', Module.End.mul_apply, ← ih, Enveloping.ι_lie]
    rfl

/-- `t_i (E j) = (ad E i) ^ r (E j) / r!` with `r = -a i j`, for `j ≠ i`. -/
theorem braidLieEquiv_E_of_ne {i j : I} (hij : i ≠ j) :
    C.braidLieEquiv hC i (CartanMatrix.serreE C.cartan j) =
      (((-C.cartan i j).toNat.factorial : ℕ) : ℂ)⁻¹ •
        (fun z => ⁅CartanMatrix.serreE C.cartan i, z⁆)^[(-C.cartan i j).toNat]
          (CartanMatrix.serreE C.cartan j) := by
  refine C.ι_injective hC ?_
  have h := C.lift_braidSubst_eq_braidAlgEquiv hC i (FreeAlgebra.ι ℂ (Sum.inl j))
  rw [Classical.lift_braidSubst_one_ι_inl_of_ne C _ _ hij, FreeAlgebra.lift_ι_apply,
    Sum.elim_inl] at h
  rw [C.ι_braidLieEquiv, map_smul, C.ι_iterate_lie, ← Enveloping.e_eq, ← Enveloping.e_eq, h]

/-- `t_i (F j) = (-1) ^ r (ad F i) ^ r (F j) / r!` with `r = -a i j`, for `j ≠ i`. -/
theorem braidLieEquiv_F_of_ne {i j : I} (hij : i ≠ j) :
    C.braidLieEquiv hC i (CartanMatrix.serreF C.cartan j) =
      ((-1 : ℂ) ^ (-C.cartan i j).toNat * (((-C.cartan i j).toNat.factorial : ℕ) : ℂ)⁻¹) •
        (fun z => ⁅CartanMatrix.serreF C.cartan i, z⁆)^[(-C.cartan i j).toNat]
          (CartanMatrix.serreF C.cartan j) := by
  refine C.ι_injective hC ?_
  have h := C.lift_braidSubst_eq_braidAlgEquiv hC i (FreeAlgebra.ι ℂ (Sum.inr (Sum.inl j)))
  rw [Classical.lift_braidSubst_one_ι_inr_inl_of_ne C _ _ hij, FreeAlgebra.lift_ι_apply,
    Sum.elim_inr, Sum.elim_inl] at h
  rw [C.ι_braidLieEquiv, map_smul, C.ι_iterate_lie, ← Enveloping.f_eq, ← Enveloping.f_eq, h]

/-- `t_i` commutes with the Chevalley involution. -/
theorem braidLieEquiv_map_chevalley (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.chevalleyLieHom (C.braidLieEquiv hC i x) =
      C.braidLieEquiv hC i (C.chevalleyLieHom x) := by
  have hcE := fun l => (C.chevalleyLieHom_gen l).2.1
  have hcF := fun l => (C.chevalleyLieHom_gen l).2.2
  have hit : ∀ (a b : Matrix.ToLieAlgebra ℂ C.cartan) (n : ℕ), (fun z => ⁅-a, z⁆)^[n] (-b) =
      (-(-1 : ℂ) ^ n) • (fun z => ⁅a, z⁆)^[n] b := by
    intro a b n
    have h := iterate_lie_smul (-1 : ℂ) (-1 : ℂ) a b n
    simp only [neg_one_smul, mul_neg_one] at h
    exact h
  refine LieHom.congr_fun (C.lieHom_ext_serre (φ := C.chevalleyLieHom.comp
    (C.braidLieEquiv hC i).toLieHom) (ψ := (C.braidLieEquiv hC i).toLieHom.comp
    C.chevalleyLieHom) (fun j => ?_) fun j => ?_) x
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, hcE, map_neg]
    rcases eq_or_ne i j with rfl | hij
    · simp only [C.braidLieEquiv_E_self, C.braidLieEquiv_F_self, map_neg, hcF]
    · rw [C.braidLieEquiv_E_of_ne hC hij, C.braidLieEquiv_F_of_ne hC hij, map_smul,
        map_iterate_lie, hcE, hcE, hit, smul_smul, ← neg_smul]
      congr 1
      ring
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, hcF, map_neg]
    rcases eq_or_ne i j with rfl | hij
    · simp only [C.braidLieEquiv_E_self, C.braidLieEquiv_F_self, map_neg, hcE]
    · rw [C.braidLieEquiv_E_of_ne hC hij, C.braidLieEquiv_F_of_ne hC hij, map_smul,
        map_iterate_lie, hcF, hcF, hit, smul_smul, ← neg_smul]
      congr 1
      rw [mul_right_comm, mul_neg, ← mul_pow, neg_one_mul, neg_neg, one_pow, neg_one_mul]

/-- An automorphism `π` of the diagram carries `t_i` to `t_(π i)`. -/
theorem braidLieEquiv_map_perm {π : Equiv.Perm I} (hπ : C.IsFormAutomorphism π) (i : I)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.permLieHom hπ (C.braidLieEquiv hC i x) =
      C.braidLieEquiv hC (π i) (C.permLieHom hπ x) := by
  have hE := fun l => (C.permLieHom_gen hπ l).2.1
  have hF := fun l => (C.permLieHom_gen hπ l).2.2
  refine LieHom.congr_fun (C.lieHom_ext_serre (φ := (C.permLieHom hπ).comp
    (C.braidLieEquiv hC i).toLieHom) (ψ := (C.braidLieEquiv hC (π i)).toLieHom.comp
    (C.permLieHom hπ)) (fun j => ?_) fun j => ?_) x
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, hE]
    rcases eq_or_ne i j with rfl | hij
    · simp only [C.braidLieEquiv_E_self, map_neg, hF]
    · rw [C.braidLieEquiv_E_of_ne hC hij, C.braidLieEquiv_E_of_ne hC (π.injective.ne hij),
        map_smul, map_iterate_lie, hE, hE, hπ.cartan_apply]
  · simp only [LieHom.comp_apply, LieEquiv.coe_toLieHom, hF]
    rcases eq_or_ne i j with rfl | hij
    · simp only [C.braidLieEquiv_F_self, map_neg, hE]
    · rw [C.braidLieEquiv_F_of_ne hC hij, C.braidLieEquiv_F_of_ne hC (π.injective.ne hij),
        map_smul, map_iterate_lie, hF, hF, hπ.cartan_apply]

/-- The composite `t_(u₁) ∘ ⋯ ∘ t_(uₙ)` along a word `u`. -/
def braidLieWord : List I → (Matrix.ToLieAlgebra ℂ C.cartan) ≃ₗ⁅ℂ⁆ (Matrix.ToLieAlgebra ℂ C.cartan)
  | [] => LieEquiv.refl
  | i :: u => (braidLieWord u).trans (C.braidLieEquiv hC i)

@[simp]
theorem braidLieWord_nil_apply (x : Matrix.ToLieAlgebra ℂ C.cartan) : C.braidLieWord hC [] x = x :=
  rfl

@[simp]
theorem braidLieWord_cons_apply (i : I) (u : List I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.braidLieWord hC (i :: u) x = C.braidLieEquiv hC i (C.braidLieWord hC u x) :=
  rfl

/-- The composite along a word is the restriction of that of the operators of `U(𝔤)`. -/
theorem ι_braidLieWord (u : List I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    Enveloping.ι C (C.braidLieWord hC u x) =
      Classical.braidWord (C.braidAlgEquiv hC) u (Enveloping.ι C x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [braidLieWord_cons_apply, ι_braidLieEquiv, ih]; rfl

/-- The composite along an appended word. -/
theorem braidLieWord_append (u v : List I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.braidLieWord hC (u ++ v) x = C.braidLieWord hC u (C.braidLieWord hC v x) := by
  induction u with
  | nil => rfl
  | cons i u ih => rw [List.cons_append, braidLieWord_cons_apply, ih, braidLieWord_cons_apply]

/-- The composite along a word commutes with the Chevalley involution. -/
theorem braidLieWord_map_chevalley (u : List I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.chevalleyLieHom (C.braidLieWord hC u x) =
      C.braidLieWord hC u (C.chevalleyLieHom x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [braidLieWord_cons_apply, braidLieEquiv_map_chevalley, ih, braidLieWord_cons_apply]

/-- An automorphism of the diagram carries the composite along `u` to that along its image. -/
theorem braidLieWord_map_perm {π : Equiv.Perm I} (hπ : C.IsFormAutomorphism π) (u : List I)
    (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.permLieHom hπ (C.braidLieWord hC u x) =
      C.braidLieWord hC (u.map π) (C.permLieHom hπ x) := by
  induction u with
  | nil => rfl
  | cons i u ih =>
    rw [braidLieWord_cons_apply, braidLieEquiv_map_perm, ih, List.map_cons,
      braidLieWord_cons_apply]

/-- `t_i` carries the root space of `γ` to that of `s_i γ`. -/
theorem braidLieEquiv_mem_rootSpace (i : I) {γ : I →₀ ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan} (hx :
    x ∈ C.rootSpace γ) :
    C.braidLieEquiv hC i x ∈ C.rootSpace (C.rootLatticeReflection i γ) := by
  refine (mem_piece_iff (D := C.toOther) (k := ℂ) (C.isFiniteType_toOther hC)).2 fun j => ?_
  rw [coroot_rootLattice_toOther]
  change ⁅CartanMatrix.serreH C.cartan j, C.braidLieEquiv hC i x⁆ =
    C.simpleCoroot j (C.rootLatticeReflection i γ) • C.braidLieEquiv hC i x
  rw [← Int.cast_smul_eq_zsmul ℂ]
  have hj : CartanMatrix.serreH C.cartan j = C.braidLieEquiv hC i
      (CartanMatrix.serreH C.cartan j - C.cartan j i • CartanMatrix.serreH C.cartan i) := by
    rw [map_sub, map_zsmul, C.braidLieEquiv_H, C.braidLieEquiv_H, C.cartan_diag]
    module
  conv_lhs => rw [hj]
  rw [← LieEquiv.map_lie, sub_lie, zsmul_lie, C.lie_serreH_of_mem hx, C.lie_serreH_of_mem hx,
    map_sub, map_zsmul, map_smul, map_smul, rootLatticeReflection_apply, map_sub,
    simpleCoroot_single, Int.cast_sub, Int.cast_mul, ← Int.cast_smul_eq_zsmul ℂ, smul_smul,
    sub_smul, mul_comm]

/-- The composite along a word carries the root space of `γ` to that of its image under the
product of the word. -/
theorem braidLieWord_mem_rootSpace (u : List I) {γ : I →₀ ℤ} {x : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ C.rootSpace γ) : C.braidLieWord hC u x ∈ C.rootSpace (C.wordProd u γ) := by
  induction u with
  | nil => exact hx
  | cons i u ih => exact C.braidLieEquiv_mem_rootSpace hC i ih

/-- A torus element that is trivial at the letters of a word commutes with its composite. -/
theorem braidLieWord_torusAut (u : List I) (c : I → ℂˣ) (hc : ∀ i ∈ u, c i = 1) (x :
    Matrix.ToLieAlgebra ℂ C.cartan) :
    C.torusAut c (C.braidLieWord hC u x) = C.braidLieWord hC u (C.torusAut c x) := by
  refine C.rootSpace_induction (p := fun x => C.torusAut c (C.braidLieWord hC u x) =
    C.braidLieWord hC u (C.torusAut c x)) x (fun γ y hy => ?_) (by simp)
    fun a b ha hb => by simp only [map_add, ha, hb]
  rw [C.torusAut_of_mem c (C.braidLieWord_mem_rootSpace hC u hy), C.torusAut_of_mem c hy,
    map_smul]
  congr 2
  unfold torusCharacter
  rw [Finsupp.prod_fintype _ _ (fun i => zpow_zero (c i)),
    Finsupp.prod_fintype _ _ (fun i => zpow_zero (c i))]
  refine Finset.prod_congr rfl fun l _ => ?_
  by_cases hl : l ∈ u
  · rw [hc l hl, one_zpow, one_zpow]
  · rw [C.wordProd_apply_of_notMem hl]

/-- `t_i ∘ t_i` is the torus element with the values `(-1) ^ a i j`. -/
theorem braidLieEquiv_braidLieEquiv (i : I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.braidLieEquiv hC i (C.braidLieEquiv hC i x) =
      C.torusAut (fun j => (-1 : ℂˣ) ^ C.cartan i j) x := by
  have hzE : ∀ j, C.braidLieEquiv hC i (C.braidLieEquiv hC i (CartanMatrix.serreE C.cartan j)) =
      (((-1 : ℂˣ) ^ C.cartan i j : ℂˣ) : ℂ) • CartanMatrix.serreE C.cartan j := by
    intro j
    rcases eq_or_ne i j with rfl | hij
    · simp [C.braidLieEquiv_E_self, C.braidLieEquiv_F_self, C.cartan_diag]
    · have hr : (((-C.cartan i j).toNat : ℕ) : ℤ) = -C.cartan i j :=
        Int.toNat_of_nonneg (by have := C.cartan_nonpos i j hij; omega)
      have hsgn : (((-1 : ℂˣ) ^ C.cartan i j : ℂˣ) : ℂ) = (-1) ^ (-C.cartan i j).toNat := by
        rw [show C.cartan i j = -(((-C.cartan i j).toNat : ℕ) : ℤ) by omega, zpow_neg,
          zpow_natCast, ← inv_pow, inv_neg_one, Units.val_pow_eq_pow_val, Units.val_neg,
          Units.val_one]
        congr 1
        omega
      have hit : ∀ (a y : Matrix.ToLieAlgebra ℂ C.cartan) (c : ℂ) (n : ℕ), (fun z => ⁅-a, z⁆)^[n] (c
          • y) =
          ((-1 : ℂ) ^ n * c) • (fun z => ⁅a, z⁆)^[n] y := fun a y c n => by
        rw [← neg_one_smul ℂ a, iterate_lie_smul]
      have hc : ∀ n z, C.braidLieEquiv hC i ((fun y => ⁅CartanMatrix.serreE C.cartan i, y⁆)^[n] z) =
          (fun y => ⁅C.braidLieEquiv hC i (CartanMatrix.serreE C.cartan i), y⁆)^[n]
            (C.braidLieEquiv hC i z) := fun n z =>
        map_iterate_lie (C.braidLieEquiv hC i).toLieHom _ z n
      rw [C.braidLieEquiv_E_of_ne hC hij, map_smul, hc, C.braidLieEquiv_E_self,
        C.braidLieEquiv_E_of_ne hC hij, hit, smul_smul, C.iterate_lie_F_iterate_lie_E hij,
        smul_smul, hsgn]
      congr 1
      have h0 : (((-C.cartan i j).toNat.factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
      field_simp
  have hzF : ∀ j, C.braidLieEquiv hC i (C.braidLieEquiv hC i (CartanMatrix.serreF C.cartan j)) =
      ((((-1 : ℂˣ) ^ C.cartan i j)⁻¹ : ℂˣ) : ℂ) • CartanMatrix.serreF C.cartan j := by
    intro j
    have h := congrArg C.chevalleyLieHom (hzE j)
    rw [braidLieEquiv_map_chevalley, braidLieEquiv_map_chevalley, map_smul,
      (C.chevalleyLieHom_gen j).2.1, map_neg, map_neg, smul_neg, neg_inj] at h
    rw [← inv_zpow, inv_neg_one, h]
  have ht : CartanMatrix.IsTorusElement C.cartan (fun j => (-1 : ℂˣ) ^ C.cartan i j)
      ((C.braidLieEquiv hC i).toLieHom.toLinearMap ∘ₗ
        (C.braidLieEquiv hC i).toLieHom.toLinearMap) :=
    ⟨fun a b => by
      simp only [LinearMap.comp_apply, LieHom.coe_toLinearMap, LieEquiv.coe_toLieHom,
        LieEquiv.map_lie], fun j => ⟨hzE j, hzF j⟩⟩
  exact LinearMap.congr_fun (C.eq_torusAut ht) x

/-- **The composite along a word and along its reverse**: the torus element with the values
`(-1) ^ α_j (2 ρ^∨)`. -/
theorem braidLieWord_braidLieWord_reverse (u : List I) (x : Matrix.ToLieAlgebra ℂ C.cartan) :
    C.braidLieWord hC u (C.braidLieWord hC u.reverse x) =
      C.torusAut (fun j => (-1 : ℂˣ) ^ C.corootSum u j) x := by
  induction u generalizing x with
  | nil =>
    simp [show (fun _ : I => (1 : ℂˣ)) = 1 from rfl, C.torusAut_one]
  | cons i u ih =>
    rw [List.reverse_cons, braidLieWord_append, braidLieWord_cons_apply, ih,
      braidLieWord_cons_apply, braidLieWord_nil_apply]
    refine C.rootSpace_induction (p := fun x => C.braidLieEquiv hC i
      (C.torusAut (fun j => (-1 : ℂˣ) ^ C.corootSum u j) (C.braidLieEquiv hC i x)) =
        C.torusAut (fun j => (-1 : ℂˣ) ^ C.corootSum (i :: u) j) x) x (fun γ y hy => ?_) (by simp)
      fun a b ha hb => by simp only [map_add, ha, hb]
    rw [C.torusAut_of_mem _ (C.braidLieEquiv_mem_rootSpace hC i hy), map_smul,
      C.braidLieEquiv_braidLieEquiv, C.torusAut_of_mem _ hy, C.torusAut_of_mem _ hy, smul_smul,
      ← Units.val_mul]
    congr 2
    have hz : ∀ (f : I → ℤ) (δ : I →₀ ℤ),
        torusCharacter (fun j => (-1 : ℂˣ) ^ f j) δ = (-1 : ℂˣ) ^ ∑ j, δ j * f j := by
      intro f δ
      rw [torusCharacter, Finsupp.prod_fintype _ _ (fun j => zpow_zero _)]
      induction (Finset.univ : Finset I) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add, ← ih, ← zpow_mul]
        congr 1
        rw [mul_comm]
    rw [hz, hz, hz, ← zpow_add]
    congr 1
    have hco : C.simpleCoroot i γ = ∑ j, γ j * C.cartan i j := by
      rw [simpleCoroot, Finsupp.liftAddHom_apply, Finsupp.sum_fintype _ _ (fun _ => map_zero _)]
      simp
    have hsingle : ∀ n : ℤ, ∑ b, single i n b * C.corootSum u b = n * C.corootSum u i := fun n => by
      rw [Finset.sum_eq_single i (fun b _ hb => by rw [Finsupp.single_eq_of_ne hb, zero_mul])
        (by simp), Finsupp.single_eq_same]
    simp only [corootSum_cons, rootLatticeReflection_apply, Finsupp.sub_apply, sub_mul,
      Finset.sum_sub_distrib, mul_sub, mul_add, Finset.sum_add_distrib]
    rw [hsingle, hco, Finset.sum_mul]
    simp only [mul_assoc]
    ring

end QuantumGroup.CartanDatum

end
