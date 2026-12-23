import Canon.RingTheory.NoncommutativeTorus.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

open QuantumTorus
open scoped lp

namespace QuantumTorus.Sanity

variable {k : Type*} [CommRing k] (t : kˣ)

/-- `l` is the class of the free generator `of 0`. -/
theorem coe_l : ((l t : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
    RingQuot.mkAlgHom k (rel k t) (MonoidAlgebra.single (FreeGroup.of 0) 1) := rfl

/-- `m` is the class of the free generator `of 1`. -/
theorem coe_m : ((m t : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
    RingQuot.mkAlgHom k (rel k t) (MonoidAlgebra.single (FreeGroup.of 1) 1) := rfl

/-- `l⁻¹` is the class of `(of 0)⁻¹`. -/
theorem coe_l_inv : (((l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
    RingQuot.mkAlgHom k (rel k t) (MonoidAlgebra.single (FreeGroup.of 0)⁻¹ 1) := rfl

/-- `m⁻¹` is the class of `(of 1)⁻¹`. -/
theorem coe_m_inv : (((m t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
    RingQuot.mkAlgHom k (rel k t) (MonoidAlgebra.single (FreeGroup.of 1)⁻¹ 1) := rfl

section lift

variable {A : Type*} [Ring A] [Algebra k A] (u v : Aˣ)
  (h : (u * v : A) = (commScalar t : k) • (v * u : A))

/-- `lift` sends `l` to `u`. -/
theorem lift_l : lift t u v h (l t) = u := by
  rw [coe_l]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- `lift` sends `m` to `v`. -/
theorem lift_m : lift t u v h (m t) = v := by
  rw [coe_m]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- `lift` sends `l⁻¹` to `u⁻¹`. -/
theorem lift_l_inv : lift t u v h ↑(l t)⁻¹ = ↑u⁻¹ := by
  rw [coe_l_inv]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

/-- `lift` sends `m⁻¹` to `v⁻¹`. -/
theorem lift_m_inv : lift t u v h ↑(m t)⁻¹ = ↑v⁻¹ := by
  rw [coe_m_inv]
  exact (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (by simp)

end lift

/-- Algebra maps out of the quantum torus agree once they agree on `l` and `m`. -/
theorem algHom_ext {A : Type*} [Ring A] [Algebra k A] {f g : QuantumTorus k t →ₐ[k] A}
    (hl : f (l t) = g (l t)) (hm : f (m t) = g (m t)) : f = g := by
  refine RingQuot.ringQuot_ext' k f g
    (MonoidAlgebra.algHom_ext' (FreeGroup.ext_hom _ _ fun i => ?_) (Subsingleton.elim _ _))
  fin_cases i
  · exact hl
  · exact hm

/-- A subalgebra containing `l^{±1}` and `m^{±1}` is everything. -/
theorem mem_of_gens (S : Subalgebra k (QuantumTorus k t)) (h0 : (l t : QuantumTorus k t) ∈ S)
    (h0' : ((l t)⁻¹ : (QuantumTorus k t)ˣ).val ∈ S) (h1 : (m t : QuantumTorus k t) ∈ S)
    (h1' : ((m t)⁻¹ : (QuantumTorus k t)ˣ).val ∈ S) (x : QuantumTorus k t) : x ∈ S := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (rel k t) x
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    induction g using FreeGroup.induction_on with
    | C1 => rw [map_one, map_one]; exact S.one_mem
    | of i => fin_cases i; exacts [h0, h1]
    | inv_of i _ => fin_cases i; exacts [h0', h1']
    | mul x y hx hy => rw [map_mul, map_mul]; exact S.mul_mem hx hy
  | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
  | smul r x hx => rw [map_smul]; exact S.smul_mem hx r

/-- The shift `g ↦ g(· + 1)` on `ℤ → k`, a unit. -/
def shiftUnit : (Module.End k (ℤ → k))ˣ where
  val := { toFun := fun g n => g (n + 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  inv := { toFun := fun g n => g (n - 1), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  val_inv := LinearMap.ext fun g => funext fun n => by simp
  inv_val := LinearMap.ext fun g => funext fun n => by simp

/-- The diagonal `g ↦ (n ↦ c^n g(n))` on `ℤ → k`, a unit. -/
def diagUnit (c : kˣ) : (Module.End k (ℤ → k))ˣ where
  val := { toFun := fun g n => ((c ^ n : kˣ) : k) * g n
           map_add' := by intro g g'; funext n; simp [mul_add]
           map_smul' := by intro r g; funext n; simp [mul_left_comm] }
  inv := { toFun := fun g n => ((c ^ (-n) : kˣ) : k) * g n
           map_add' := by intro g g'; funext n; simp [mul_add]
           map_smul' := by intro r g; funext n; simp [mul_left_comm] }
  val_inv := LinearMap.ext fun g => funext fun n => by simp [zpow_neg]
  inv_val := LinearMap.ext fun g => funext fun n => by simp [zpow_neg]

/-- The representation `l ↦ shift`, `m ↦ diagonal by (t²)^n` of the quantum torus. -/
noncomputable def shiftRep : QuantumTorus k t →ₐ[k] Module.End k (ℤ → k) :=
  lift t shiftUnit (diagUnit (commScalar t)) (LinearMap.ext fun g => funext fun n => by
    simp [shiftUnit, diagUnit, zpow_add_one, mul_comm, mul_left_comm])

/-- The quantum torus over a nonzero ring is nonzero. -/
theorem nontrivial_quantumTorus [Nontrivial k] : Nontrivial (QuantumTorus k t) :=
  nontrivial_of_ne 1 0 fun h => by
    have := congrArg (fun x => shiftRep t x (fun _ => (1 : k)) 0) h
    simp at this

/-- `l⁻¹ ≠ l` in the quantum torus over a nonzero ring. -/
theorem l_inv_ne_l [Nontrivial k] : (((l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) ≠ l t := by
  intro h
  have := congrArg (fun x => shiftRep t x (Pi.single 0 1) 1) h
  simp [shiftRep, lift_l, lift_l_inv, shiftUnit] at this

/-- Characterisation, in the sources' convention: `lm = t² ml`. -/
theorem l_mul_m :
    (l t * m t : QuantumTorus k t) = ((t : k) ^ 2) • (m t * l t : QuantumTorus k t) := by
  have h : (l t * m t : QuantumTorus k t) =
      (commScalar t : k) • (m t * l t : QuantumTorus k t) := by
    simp only [l, m, unitOf, MonoidHom.coe_toHomUnits, MonoidHom.comp_apply,
      MonoidAlgebra.of_apply, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]
    have hs := map_smul (RingQuot.mkAlgHom k (rel k t)) (commScalar t : k)
      (MonoidAlgebra.single (FreeGroup.of 1 * FreeGroup.of 0) (1 : k))
    rw [MonoidAlgebra.smul_single', mul_one] at hs
    exact (RingQuot.mkAlgHom_rel k (s := rel k t) ⟨rfl, rfl⟩).trans hs
  simpa [commScalar] using h

/-- At `t = 1` the noncommutative torus is commutative (functions on the classical
torus). -/
theorem mul_comm_of_t_eq_one (a b : QuantumTorus k 1) : a * b = b * a := by
  have hlm : Commute (l (1 : kˣ) : QuantumTorus k 1) (m (1 : kˣ) : QuantumTorus k 1) := by
    simpa [Commute, SemiconjBy] using l_mul_m (k := k) 1
  have key : ∀ x : QuantumTorus k 1, Commute x (l (1 : kˣ) : QuantumTorus k 1) →
      Commute x (m (1 : kˣ) : QuantumTorus k 1) → ∀ y, Commute x y := by
    intro x hl hm y
    have := mem_of_gens (1 : kˣ) (Subalgebra.centralizer k {x}) ?_ ?_ ?_ ?_ y
    · exact ((Subalgebra.mem_centralizer_iff k).1 this x rfl)
    all_goals
      rw [Subalgebra.mem_centralizer_iff]
      rintro g rfl
    exacts [hl, hl.units_inv_right, hm, hm.units_inv_right]
  exact key a (key (l (1 : kˣ) : QuantumTorus k 1) (Commute.refl _) hlm a).symm
    (key (m (1 : kˣ) : QuantumTorus k 1) hlm.symm (Commute.refl _) a).symm b

/-- Non-instance: for `t² ≠ 1` the generators do not commute. -/
theorem l_mul_m_ne (ht : (t : k) ^ 2 ≠ 1) : (l t * m t : QuantumTorus k t) ≠ m t * l t := by
  intro h
  have := congrArg (fun x => shiftRep t x (fun _ => (1 : k)) 0) h
  exact ht (by simpa [shiftRep, lift_l, lift_m, shiftUnit, diagUnit, commScalar] using this)

/-- Rieffel's formula, easiest instance: `e_{1,0} e_{0,1} = t e_{1,1}`. -/
theorem rieffelGen_10_mul_01 :
    rieffelGen t 1 0 * rieffelGen t 0 1 = (t : k) • rieffelGen t 1 1 := by
  simp [rieffelGen, smul_smul]

/-- Rieffel's formula, reversed order: `e_{0,1} e_{1,0} = t⁻¹ e_{1,1}`. -/
theorem rieffelGen_01_mul_10 :
    rieffelGen t 0 1 * rieffelGen t 1 0 = ((t⁻¹ : kˣ) : k) • rieffelGen t 1 1 := by
  rw [show rieffelGen t 0 1 = (m t : QuantumTorus k t) by simp [rieffelGen],
    show rieffelGen t 1 0 = (l t : QuantumTorus k t) by simp [rieffelGen],
    show rieffelGen t 1 1 = ((t⁻¹ : kˣ) : k) • (l t * m t : QuantumTorus k t) by simp [rieffelGen],
    l_mul_m]
  simp [smul_smul, pow_two]

/-- `Θ(e_{1,1}) = e_{-1,-1}`. -/
theorem theta_rieffelGen_11 : theta t (rieffelGen t 1 1) = rieffelGen t (-1) (-1) := by
  simp [rieffelGen, theta, lift_l, lift_m]

/-- `Θ` has order two. -/
theorem theta_comp_theta : (theta t).comp (theta t) = AlgHom.id k (QuantumTorus k t) := by
  apply algHom_ext t <;> simp [theta, lift_l, lift_m, lift_l_inv, lift_m_inv]

/-- Non-instance: `Θ` is not the identity. -/
theorem theta_ne_id [Nontrivial k] : theta t ≠ AlgHom.id k (QuantumTorus k t) := by
  intro h
  have := DFunLike.congr_fun h (l t : QuantumTorus k t)
  rw [theta, lift_l, AlgHom.id_apply] at this
  exact l_inv_ne_l t this

/-- A noncommutative cosine `e_{1,1} + e_{-1,-1}` is `Θ`-invariant. -/
theorem cosine_mem_invariantSubalgebra :
    rieffelGen t 1 1 + rieffelGen t (-1) (-1) ∈ invariantSubalgebra t := by
  simp [invariantSubalgebra, AlgHom.mem_equalizer, rieffelGen, theta, lift_l, lift_m, lift_l_inv,
    lift_m_inv, add_comm]

/-- Non-instance: `l` is not `Θ`-invariant. -/
theorem l_not_mem_invariantSubalgebra [Nontrivial k] :
    (l t : QuantumTorus k t) ∉ invariantSubalgebra t := by
  intro h
  rw [invariantSubalgebra, AlgHom.mem_equalizer, AlgHom.id_apply, theta, lift_l] at h
  exact l_inv_ne_l t h

/-- `l` and `m` lie in the quantum plane. -/
theorem l_m_mem_quantumPlane :
    (l t : QuantumTorus k t) ∈ quantumPlane t ∧ (m t : QuantumTorus k t) ∈ quantumPlane t :=
  ⟨Algebra.subset_adjoin (by simp), Algebra.subset_adjoin (by simp)⟩

/-- Endomorphisms of `ℤ → k` preserving the functions that vanish on positive integers. -/
def stab : Subalgebra k (Module.End k (ℤ → k)) where
  carrier := {A | ∀ g : ℤ → k, (∀ n, 0 < n → g n = 0) → ∀ n, 0 < n → A g n = 0}
  mul_mem' := fun hA hB g hg => hA _ (hB g hg)
  add_mem' := fun hA hB g hg n hn => by simp [hA g hg n hn, hB g hg n hn]
  algebraMap_mem' := fun r g hg n hn => by simp [hg n hn]

/-- Membership in `stab`. -/
theorem mem_stab {A : Module.End k (ℤ → k)} :
    A ∈ (stab : Subalgebra k (Module.End k (ℤ → k))) ↔
      ∀ g : ℤ → k, (∀ n, 0 < n → g n = 0) → ∀ n, 0 < n → A g n = 0 := Iff.rfl

/-- Non-instance: `l⁻¹` is not in the quantum plane. -/
theorem l_inv_not_mem_quantumPlane [Nontrivial k] :
    (((l t)⁻¹ : (QuantumTorus k t)ˣ) : QuantumTorus k t) ∉ quantumPlane t := by
  intro h
  have hsub : {(l t : QuantumTorus k t), (m t : QuantumTorus k t)} ⊆
      ((stab.comap (shiftRep t) : Subalgebra k (QuantumTorus k t)) : Set (QuantumTorus k t)) := by
    rintro _ (rfl | rfl) <;> simp only [SetLike.mem_coe, Subalgebra.mem_comap, mem_stab] <;>
      intro g hg n hn
    · simp only [shiftRep, lift_l, shiftUnit, LinearMap.coe_mk, AddHom.coe_mk]
      exact hg _ (by omega)
    · simp [shiftRep, lift_m, diagUnit, hg n hn]
  have := mem_stab.1 ((Subalgebra.mem_comap _ _ _).1 (Algebra.adjoin_le hsub h)) (Pi.single 0 1)
    (fun n hn => by simp [hn.ne']) 1 one_pos
  simp [shiftRep, lift_l_inv, shiftUnit] at this

/-- The right quotient of `lm` by `m` is `l`. -/
theorem rightDiv_lm_m [Nontrivial k] :
    rightDiv t (⟨l t, (l_m_mem_quantumPlane t).1⟩ * ⟨m t, (l_m_mem_quantumPlane t).2⟩)
      ⟨m t, (l_m_mem_quantumPlane t).2⟩ = ⟨l t, (l_m_mem_quantumPlane t).1⟩ := by
  set L : quantumPlane t := ⟨l t, (l_m_mem_quantumPlane t).1⟩
  set M : quantumPlane t := ⟨m t, (l_m_mem_quantumPlane t).2⟩
  have := nontrivial_quantumTorus t
  have hM : M ≠ 0 := fun h => (m t).ne_zero (congrArg Subtype.val h)
  have hd : MulOpposite.op M ∣ MulOpposite.op (L * M) := ⟨MulOpposite.op L, by simp⟩
  rw [rightDiv, dif_pos ⟨hM, hd⟩]
  apply Subtype.ext
  have spec := congrArg (fun x => ((MulOpposite.unop x : quantumPlane t) : QuantumTorus k t))
    (Classical.choose_spec (⟨hM, hd⟩ : M ≠ 0 ∧ MulOpposite.op M ∣ MulOpposite.op (L * M)).2)
  simp only [MulOpposite.unop_op, MulOpposite.unop_mul, Subalgebra.coe_mul] at spec
  exact ((m t).mul_left_inj.1 spec).symm

/-- Degenerate case: the right quotient by `0` is `0`. -/
theorem rightDiv_zero (u : quantumPlane t) : rightDiv t u 0 = 0 := by
  simp [rightDiv]

omit t in
/-- The comparison map `C_1[l^{±1}, m^{±1}] → k[ℤ²]`, `l ↦ X^{(1,0)}`, `m ↦ X^{(0,1)}`. -/
noncomputable def toLaurent : QuantumTorus k 1 →ₐ[k] AddMonoidAlgebra k (ℤ × ℤ) :=
  lift 1 ((AddMonoidAlgebra.of k (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd (1, 0)))
    ((AddMonoidAlgebra.of k (ℤ × ℤ)).toHomUnits (Multiplicative.ofAdd (0, 1)))
    (by simp [commScalar, mul_comm])

omit t in
/-- At `t = 1` the quantum plane is the polynomial ring `k[l, m]`: its image in `k[ℤ²]` is
the range of `k[x, y] → k[ℤ²]`, `x ↦ X^{(1,0)}`, `y ↦ X^{(0,1)}`. -/
theorem map_quantumPlane_one_toLaurent :
    (quantumPlane (1 : kˣ)).map toLaurent =
      (MvPolynomial.aeval ![AddMonoidAlgebra.single ((1, 0) : ℤ × ℤ) (1 : k),
        AddMonoidAlgebra.single ((0, 1) : ℤ × ℤ) (1 : k)]).range := by
  rw [quantumPlane, ← Algebra.adjoin_image, ← Algebra.adjoin_range_eq_range_aeval,
    Set.image_pair, toLaurent, lift_l, lift_m]
  simp [Matrix.range_cons, Set.range_unique, Set.union_singleton, Set.pair_comm]

end QuantumTorus.Sanity

namespace RotationAlgebra.Sanity

open RotationAlgebra

/-- Twisted shifts compose by adding translations and multiplying phases. -/
theorem phaseShift_mul (a b : ℤ × ℤ) (w w' : ℤ × ℤ → Circle) :
    phaseShift a w * phaseShift b w' = phaseShift (a + b) fun x => w x * w' (x - a) := by
  ext f x
  simp [phaseShift, mul_apply_eq_comp, sub_sub, mul_assoc]

/-- A phase scalar multiplies the weight. -/
theorem smul_phaseShift (c : Circle) (a : ℤ × ℤ) (w : ℤ × ℤ → Circle) :
    (c : ℂ) • phaseShift a w = phaseShift a fun x => c * w x := by
  ext f x
  simp [phaseShift, mul_assoc]

/-- Rieffel's formula in `A_θ`: `e_{1,0} e_{0,1} = t e_{1,1}`, `t = e^{πiθ}`. -/
theorem regularUnitary_10_mul_01 (θ : ℝ) :
    regularUnitary θ 1 0 * regularUnitary θ 0 1 = (Circle.exp (Real.pi * θ) : ℂ) • regularUnitary θ 1 1 := by
  rw [regularUnitary, regularUnitary, regularUnitary, phaseShift_mul, smul_phaseShift]
  congr 1
  all_goals first
    | rfl
    | (funext x; simp only [Prod.fst_sub, Prod.snd_sub]; group)

/-- Rieffel's formula in `A_θ`, reversed order: `e_{0,1} e_{1,0} = t⁻¹ e_{1,1}`. -/
theorem regularUnitary_01_mul_10 (θ : ℝ) :
    regularUnitary θ 0 1 * regularUnitary θ 1 0 =
      (((Circle.exp (Real.pi * θ))⁻¹ : Circle) : ℂ) • regularUnitary θ 1 1 := by
  rw [regularUnitary, regularUnitary, regularUnitary, phaseShift_mul, smul_phaseShift]
  congr 1
  all_goals first
    | rfl
    | (funext x; simp only [Prod.fst_sub, Prod.snd_sub]; group)

/-- At `θ = 0` the generators commute (the classical torus). -/
theorem regularUnitary_comm_zero :
    regularUnitary 0 1 0 * regularUnitary 0 0 1 = regularUnitary 0 0 1 * regularUnitary 0 1 0 := by
  rw [regularUnitary_10_mul_01, regularUnitary_01_mul_10]
  simp

/-- The value of a twisted shift. -/
theorem phaseShift_apply (a : ℤ × ℤ) (w : ℤ × ℤ → Circle) (f : ℓ²(ℤ × ℤ, ℂ)) (x : ℤ × ℤ) :
    phaseShift a w f x = w x * f (x - a) := rfl

/-- The adjoint of `e_{p,q}` is `e_{-p,-q}`. -/
theorem regularUnitary_star (θ : ℝ) (p q : ℤ) : star (regularUnitary θ p q) = regularUnitary θ (-p) (-q) := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← (Equiv.subRight ((p, q) : ℤ × ℤ)).tsum_eq]
  congr 1
  funext x
  have hx : x - (p, q) - (-p, -q) = x := by ext <;> simp
  have he : -(-p * (x - (p, q)).2 - -q * (x - (p, q)).1) = p * x.2 - q * x.1 := by
    simp only [Prod.snd_sub, Prod.fst_sub]; ring
  simp only [regularUnitary, phaseShift_apply, Equiv.subRight_apply, RCLike.inner_apply, map_mul, hx]
  rw [← Circle.coe_inv_eq_conj, ← zpow_neg, he]
  ring

/-- At `θ = 0` any two Rieffel operators commute. -/
theorem regularUnitary_zero_mul_comm (p q r s : ℤ) :
    regularUnitary 0 p q * regularUnitary 0 r s = regularUnitary 0 r s * regularUnitary 0 p q := by
  simp only [regularUnitary, phaseShift_mul, mul_zero, Circle.exp_zero, one_zpow, mul_one,
    add_comm (p, q)]

/-- `A_0` is commutative (it is `C(T²)`, the classical torus). -/
theorem mul_comm_regularRotationAlgebra_zero (x y : regularRotationAlgebra 0) : x * y = y * x := by
  have := StarAlgebra.isMulCommutative_adjoin ℂ
    (s := Set.range fun pq : ℤ × ℤ => regularUnitary 0 pq.1 pq.2)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; exact regularUnitary_zero_mul_comm _ _ _ _)
    (by rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩; rw [regularUnitary_star]; exact regularUnitary_zero_mul_comm _ _ _ _)
  exact (StarSubalgebra.commRingTopologicalClosure _ mul_comm').mul_comm x y

/-- Non-instance: `A_0` is not all of `B(ℓ²(ℤ²))`, which contains the non-commuting `e_{1,0}`,
`e_{0,1}` of `A_{1/2}`. -/
theorem regularRotationAlgebra_zero_ne_top : regularRotationAlgebra 0 ≠ ⊤ := by
  intro h
  have hA : regularUnitary (1 / 2) 1 0 ∈ regularRotationAlgebra 0 := h ▸ StarSubalgebra.mem_top
  have hB : regularUnitary (1 / 2) 0 1 ∈ regularRotationAlgebra 0 := h ▸ StarSubalgebra.mem_top
  have hc := congrArg Subtype.val (mul_comm_regularRotationAlgebra_zero ⟨_, hA⟩ ⟨_, hB⟩)
  simp only [MulMemClass.coe_mul, regularUnitary_10_mul_01, regularUnitary_01_mul_10] at hc
  have := congrArg (fun T => T (lp.single 2 ((0, 0) : ℤ × ℤ) (1 : ℂ)) (1, 1)) hc
  simp [regularUnitary, phaseShift_apply, Circle.coe_exp] at this
  have h1 : Complex.exp (Real.pi * Complex.I) = 1 := by
    rw [show (Real.pi : ℂ) * Complex.I = Real.pi * 2⁻¹ * Complex.I + Real.pi * 2⁻¹ * Complex.I by
      ring, Complex.exp_add]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  rw [Complex.exp_pi_mul_I] at h1
  norm_num at h1

/-- `A_θ` is norm closed, so a C*-algebra. -/
theorem isClosed_regularRotationAlgebra (θ : ℝ) :
    IsClosed ((regularRotationAlgebra θ : StarSubalgebra ℂ _) : Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) :=
  StarSubalgebra.isClosed_topologicalClosure _

/-- Every Rieffel generator lies in `A_θ`. -/
theorem regularUnitary_mem_regularRotationAlgebra (θ : ℝ) (p q : ℤ) : regularUnitary θ p q ∈ regularRotationAlgebra θ :=
  StarSubalgebra.le_topologicalClosure _ (StarAlgebra.subset_adjoin ℂ _ ⟨(p, q), rfl⟩)

end RotationAlgebra.Sanity

namespace QuantumTorus.Sanity

/-- At `t = 2` over `ℚ` the commutation scalar is `t² = 4`; fails for the opposite
convention `t⁻²` (value `1/4`).
Catalogue: qt-def-noncommutative-torus-algebraic-laurent-polynomial-model. -/
theorem commScalar_two_rat :
    ((QuantumTorus.commScalar (Units.mk0 (2 : ℚ) two_ne_zero) : ℚˣ) : ℚ) = 4 := by
  norm_num [QuantumTorus.commScalar]

/-- Rieffel's formula `e_{1,0} e_{0,1} = t e_{1,1}` at `k = ℂ`, `t = i`; fails for the
normalisation `t^{pq}` (which gives `e_{1,0} e_{0,1} = -t e_{1,1}` here).
Catalogue: qt-con-rieffel-s-rotation-algebra-generators. -/
theorem rieffelGen_10_mul_01_I :
    QuantumTorus.rieffelGen (Units.mk0 Complex.I Complex.I_ne_zero) 1 0 *
        QuantumTorus.rieffelGen (Units.mk0 Complex.I Complex.I_ne_zero) 0 1 =
      ((Units.mk0 Complex.I Complex.I_ne_zero : ℂˣ) : ℂ) •
        QuantumTorus.rieffelGen (Units.mk0 Complex.I Complex.I_ne_zero) 1 1 :=
  rieffelGen_10_mul_01 _

/-- Non-instance at `k = ℚ`, `t = 1`: `Θ(l) = l⁻¹ ≠ l`; fails when `Θ` is the identity.
Catalogue: qt-def-order-two-automorphism-of-the-noncommutative-torus-laurent-p. -/
theorem theta_l_ne_l_rat :
    QuantumTorus.theta (1 : ℚˣ) (QuantumTorus.l (1 : ℚˣ) : QuantumTorus ℚ 1) ≠
      (QuantumTorus.l (1 : ℚˣ) : QuantumTorus ℚ 1) := by
  rw [QuantumTorus.theta, lift_l]
  exact l_inv_ne_l (k := ℚ) 1

/-- Non-instance at `k = ℚ`, `t = 1`: `l` is not `Θ`-invariant; fails when the invariant
subalgebra is everything.
Catalogue: qt-def-invariant-subalgebra-of-the-noncommutative-torus-laurent-pol. -/
theorem l_not_mem_invariantSubalgebra_rat :
    (QuantumTorus.l (1 : ℚˣ) : QuantumTorus ℚ 1) ∉ QuantumTorus.invariantSubalgebra (1 : ℚˣ) :=
  l_not_mem_invariantSubalgebra (k := ℚ) 1

/-- Non-instance at `k = ℚ`, `t = 1`: `l⁻¹` is not in the quantum plane; fails for the quadrant
generated by `l⁻¹, m⁻¹`.
Catalogue: qt-def-quantum-plane. -/
theorem l_inv_not_mem_quantumPlane_rat :
    (((QuantumTorus.l (1 : ℚˣ))⁻¹ : (QuantumTorus ℚ 1)ˣ) : QuantumTorus ℚ 1) ∉
      QuantumTorus.quantumPlane (1 : ℚˣ) :=
  l_inv_not_mem_quantumPlane (k := ℚ) 1

/-- The right quotient of `lm` by `m` is `l`, at `k = ℂ`, `t = i`; fails for the left quotient
(which is `m⁻¹lm = t² l = -l` here).
Catalogue: qt-not-right-division-notation-in-the-noncommutative-plane. -/
theorem rightDiv_lm_m_I
    (hl : (QuantumTorus.l (Units.mk0 Complex.I Complex.I_ne_zero) :
      QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) ∈
        QuantumTorus.quantumPlane (Units.mk0 Complex.I Complex.I_ne_zero))
    (hm : (QuantumTorus.m (Units.mk0 Complex.I Complex.I_ne_zero) :
      QuantumTorus ℂ (Units.mk0 Complex.I Complex.I_ne_zero)) ∈
        QuantumTorus.quantumPlane (Units.mk0 Complex.I Complex.I_ne_zero)) :
    QuantumTorus.rightDiv (Units.mk0 Complex.I Complex.I_ne_zero) (⟨_, hl⟩ * ⟨_, hm⟩) ⟨_, hm⟩ =
      ⟨_, hl⟩ :=
  rightDiv_lm_m _

end QuantumTorus.Sanity

namespace RotationAlgebra.Sanity

/-- At `θ = 1/2` (`t = i`): `e_{1,0} δ_{(0,1)}` has value `t^{ps-qr} = t = i` at `(1,1)`;
fails for the opposite phase `t^{qr-ps}` (value `-i`).
Catalogue: qt-con-rieffel-s-rotation-algebra-generators. -/
theorem regularUnitary_half_10_single_apply :
    RotationAlgebra.regularUnitary (1 / 2) 1 0 (lp.single 2 ((0, 1) : ℤ × ℤ) (1 : ℂ)) (1, 1) =
      Complex.I := by
  simp [RotationAlgebra.regularUnitary, phaseShift_apply, Circle.coe_exp]
  rw [show (Real.pi * 2⁻¹ * Complex.I : ℂ) = Real.pi / 2 * Complex.I by ring,
    Complex.exp_pi_div_two_mul_I]

/-- The untwisted shift by `(1,0)` moves `δ_{(0,0)}` to `δ_{(1,0)}`; fails for a shift
by `-a`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem phaseShift_10_single_apply :
    RotationAlgebra.phaseShift (1, 0) (fun _ => 1) (lp.single 2 ((0, 0) : ℤ × ℤ) (1 : ℂ))
      (1, 0) = 1 := by
  simp [phaseShift_apply]

/-- `A_0` is norm closed, so a C*-algebra; fails for the `*`-algebra of the `e_{p,q}` without
its norm closure, which misses `∑ 2⁻ⁿ e_{n,0}` (it sends `δ_{(0,0)}` to a vector of infinite
support).
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem isClosed_regularRotationAlgebra_zero :
    IsClosed ((regularRotationAlgebra 0 : StarSubalgebra ℂ (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) :
      Set (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))) :=
  isClosed_regularRotationAlgebra 0

end RotationAlgebra.Sanity

namespace RotationAlgebra.Sanity

/-- The commutation relation of `A_θ`: `e_{1,0} e_{0,1} = t² e_{0,1} e_{1,0}` with
`t = e^{πiθ}`, that is `lm = t² ml` for `l = e_{1,0}` and `m = e_{0,1}`.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularUnitary_10_mul_01_eq_sq_smul (θ : ℝ) :
    RotationAlgebra.regularUnitary θ 1 0 * RotationAlgebra.regularUnitary θ 0 1 =
      ((Circle.exp (Real.pi * θ) : ℂ) ^ 2) •
        (RotationAlgebra.regularUnitary θ 0 1 * RotationAlgebra.regularUnitary θ 1 0) := by
  rw [regularUnitary_10_mul_01, regularUnitary_01_mul_10, smul_smul]
  congr 1
  have hc := Circle.coe_ne_zero (Circle.exp (Real.pi * θ))
  rw [Circle.coe_inv]
  field_simp

/-- At `θ = 1/2` (`t = i`, `t² = -1`): `A_{1/2}` is not commutative, since `e_{1,0}` and
`e_{0,1}` lie in it and anticommute; a sound, non-degenerate rotation algebra.
Catalogue: qt-def-noncommutative-torus-c-algebraic-model. -/
theorem regularRotationAlgebra_half_exists_mul_ne :
    ∃ x y : regularRotationAlgebra (1 / 2), x * y ≠ y * x := by
  refine ⟨⟨_, regularUnitary_mem_regularRotationAlgebra (1 / 2) 1 0⟩,
    ⟨_, regularUnitary_mem_regularRotationAlgebra (1 / 2) 0 1⟩, fun h => ?_⟩
  have hc := congrArg Subtype.val h
  simp only [MulMemClass.coe_mul, regularUnitary_10_mul_01, regularUnitary_01_mul_10] at hc
  have := congrArg (fun T => T (lp.single 2 ((0, 0) : ℤ × ℤ) (1 : ℂ)) (1, 1)) hc
  simp [regularUnitary, phaseShift_apply, Circle.coe_exp] at this
  have h1 : Complex.exp (Real.pi * Complex.I) = 1 := by
    rw [show (Real.pi : ℂ) * Complex.I = Real.pi * 2⁻¹ * Complex.I + Real.pi * 2⁻¹ * Complex.I by
      ring, Complex.exp_add]
    nth_rewrite 2 [this]
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  rw [Complex.exp_pi_mul_I] at h1
  norm_num at h1

end RotationAlgebra.Sanity

namespace QuantumTorus.RieffelSanity

open QuantumTorus.Sanity

/-- In a group, if `a b = z b a` with `z` commuting with `a` and `b`, then
`a^p b^q = z^(pq) b^q a^p` for all integers `p`, `q`. -/
theorem zpow_mul_zpow_of_mul_eq {G : Type*} [Group G] {a b z : G} (hza : Commute z a)
    (hzb : Commute z b) (h : a * b = z * b * a) (p q : ℤ) :
    a ^ p * b ^ q = z ^ (p * q) * b ^ q * a ^ p := by
  have h1 : SemiconjBy a b (z * b) := h
  have h2 : SemiconjBy a (b ^ q) (z ^ q * b ^ q) := by
    have h' := h1.zpow_right q
    rwa [hzb.mul_zpow] at h'
  have hzq : Commute (z ^ q) a := hza.zpow_left q
  have h3 : SemiconjBy (b ^ q) a ((z ^ q)⁻¹ * a) := by
    have h' := h2.eq
    rw [SemiconjBy, mul_assoc, h', ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
  have h4 := h3.zpow_right p
  rw [hzq.inv_left.mul_zpow] at h4
  have h5 := h4.eq
  have hz1 : z ^ (p * q) * ((z ^ q)⁻¹) ^ p = 1 := by
    rw [inv_zpow, ← zpow_mul, mul_comm q p, mul_inv_cancel]
  rw [mul_assoc, h5, ← mul_assoc, ← mul_assoc, hz1, one_mul]

/-- Regrouping a product of two monomials when scalars are central. -/
theorem monomial_mul_monomial {G : Type*} [Group G] {A B C D z₁ z₂ z₃ : G}
    (h₂ : Commute z₂ (A * B)) (h₃ : Commute z₃ A) (hBC : B * C = z₃ * (C * B)) :
    (z₁ * (A * B)) * (z₂ * (C * D)) = z₁ * z₂ * z₃ * ((A * C) * (B * D)) := by
  calc (z₁ * (A * B)) * (z₂ * (C * D)) = z₁ * ((A * B) * z₂) * (C * D) := by group
    _ = z₁ * (z₂ * (A * B)) * (C * D) := by rw [h₂.eq]
    _ = z₁ * z₂ * (A * (B * C) * D) := by group
    _ = z₁ * z₂ * (A * (z₃ * (C * B)) * D) := by rw [hBC]
    _ = z₁ * z₂ * ((A * z₃) * (C * B) * D) := by group
    _ = z₁ * z₂ * ((z₃ * A) * (C * B) * D) := by rw [h₃.eq]
    _ = z₁ * z₂ * z₃ * ((A * C) * (B * D)) := by group

variable {k : Type*} [CommRing k] (t : kˣ)

/-- The scalar `t`, as a central unit of the quantum torus. -/
noncomputable def scalarUnit : (QuantumTorus k t)ˣ :=
  Units.map (algebraMap k (QuantumTorus k t)).toMonoidHom t

/-- The scalar unit commutes with every unit. -/
theorem scalarUnit_commute (x : (QuantumTorus k t)ˣ) : Commute (scalarUnit t) x :=
  Units.ext (Algebra.commutes (t : k) (x : QuantumTorus k t))

/-- An integer power of the scalar unit is the scalar `t ^ n`. -/
theorem coe_scalarUnit_zpow (n : ℤ) :
    ((scalarUnit t ^ n : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
      algebraMap k (QuantumTorus k t) ((t ^ n : kˣ) : k) := by
  rw [scalarUnit, ← map_zpow]
  rfl

/-- The defining relation among units, `l m = t² m l`. -/
theorem l_mul_m_units : l t * m t = scalarUnit t ^ (2 : ℤ) * m t * l t := by
  refine Units.ext ?_
  have h := l_mul_m t
  rw [Algebra.smul_def] at h
  rw [Units.val_mul, Units.val_mul, Units.val_mul, coe_scalarUnit_zpow, mul_assoc, h]
  simp

/-- Rieffel's generator is the unit `t^(-pq) l^p m^q`. -/
theorem rieffelGen_eq_coe (p q : ℤ) :
    rieffelGen t p q = ((scalarUnit t ^ (-(p * q)) * (l t ^ p * m t ^ q) : (QuantumTorus k t)ˣ) :
      QuantumTorus k t) := by
  rw [rieffelGen, Algebra.smul_def, ← coe_scalarUnit_zpow, ← Units.val_mul]

/-- The commutation rule for powers of the generators: `l^p m^q = t^(2pq) m^q l^p` for all
integers `p`, `q`. -/
theorem l_zpow_mul_m_zpow (p q : ℤ) :
    l t ^ p * m t ^ q = scalarUnit t ^ (2 * (p * q)) * m t ^ q * l t ^ p := by
  have h := zpow_mul_zpow_of_mul_eq ((scalarUnit_commute t (l t)).zpow_left 2)
    ((scalarUnit_commute t (m t)).zpow_left 2) (l_mul_m_units t) p q
  rwa [← zpow_mul] at h

/-- Rieffel's multiplication rule, for all integers `p`, `q`, `r`, `s`:
`e_{p,q} e_{r,s} = t^(ps - qr) e_{p+r,q+s}`. -/
theorem rieffelGen_mul (p q r s : ℤ) :
    rieffelGen t p q * rieffelGen t r s =
      ((t ^ (p * s - q * r) : kˣ) : k) • rieffelGen t (p + r) (q + s) := by
  have hc := scalarUnit_commute t
  have key : (scalarUnit t ^ (-(p * q)) * (l t ^ p * m t ^ q)) *
      (scalarUnit t ^ (-(r * s)) * (l t ^ r * m t ^ s)) =
      scalarUnit t ^ (p * s - q * r) *
        (scalarUnit t ^ (-((p + r) * (q + s))) * (l t ^ (p + r) * m t ^ (q + s))) := by
    have h1 : m t ^ q * l t ^ r = scalarUnit t ^ (-(2 * (r * q))) * (l t ^ r * m t ^ q) := by
      rw [l_zpow_mul_m_zpow, ← mul_assoc, ← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero,
        one_mul]
    rw [monomial_mul_monomial ((hc _).zpow_left _) ((hc _).zpow_left _) h1, ← zpow_add,
      ← zpow_add, ← zpow_add, ← zpow_add, ← mul_assoc (scalarUnit t ^ (p * s - q * r)),
      ← zpow_add]
    congr 2
    ring
  rw [rieffelGen_eq_coe, rieffelGen_eq_coe, rieffelGen_eq_coe, ← Units.val_mul, key,
    Units.val_mul, coe_scalarUnit_zpow, Algebra.smul_def]

/-- Value: `e_{0,0} = 1`. -/
theorem rieffelGen_zero_zero : rieffelGen t 0 0 = 1 := by
  simp [rieffelGen]

/-- Value: `e_{1,0} = l`. -/
theorem rieffelGen_one_zero : rieffelGen t 1 0 = l t := by
  simp [rieffelGen]

/-- Value: `e_{0,1} = m`. -/
theorem rieffelGen_zero_one : rieffelGen t 0 1 = m t := by
  simp [rieffelGen]

/-- Each `e_{p,q}` is invertible, with inverse `e_{-p,-q}`. -/
theorem rieffelGen_mul_neg (p q : ℤ) : rieffelGen t p q * rieffelGen t (-p) (-q) = 1 := by
  rw [rieffelGen_mul, add_neg_cancel, add_neg_cancel, rieffelGen_zero_zero,
    show p * -q - q * -p = 0 by ring, zpow_zero, Units.val_one, one_smul]

/-- Two of Rieffel's generators commute up to the scalar `t^(2(ps - qr))`, twice the determinant
of the matrix with rows `(p, q)` and `(r, s)`. -/
theorem rieffelGen_mul_comm (p q r s : ℤ) :
    rieffelGen t p q * rieffelGen t r s =
      ((t ^ (2 * (p * s - q * r)) : kˣ) : k) • (rieffelGen t r s * rieffelGen t p q) := by
  rw [rieffelGen_mul, rieffelGen_mul, smul_smul, ← Units.val_mul, ← zpow_add, add_comm r p,
    add_comm s q]
  congr 3
  ring

/-- The elements `e_{p,q}` span the quantum torus. -/
theorem span_range_rieffelGen :
    Submodule.span k (Set.range fun pq : ℤ × ℤ => rieffelGen t pq.1 pq.2) = ⊤ := by
  set S : Set (QuantumTorus k t) := Set.range fun pq : ℤ × ℤ => rieffelGen t pq.1 pq.2 with hS
  have hmem : ∀ p q : ℤ, rieffelGen t p q ∈ Submodule.span k S := fun p q =>
    Submodule.subset_span ⟨(p, q), rfl⟩
  have hmul : ∀ x y, x ∈ Submodule.span k S → y ∈ Submodule.span k S →
      x * y ∈ Submodule.span k S := by
    intro x y hx hy
    have h := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_le.mpr ?_ h
    rintro _ ⟨_, ⟨⟨p, q⟩, rfl⟩, _, ⟨⟨r, s⟩, rfl⟩, rfl⟩
    simp only [rieffelGen_mul]
    exact Submodule.smul_mem _ _ (hmem _ _)
  have hone : (1 : QuantumTorus k t) ∈ Submodule.span k S := by
    rw [← rieffelGen_zero_zero t]
    exact hmem 0 0
  refine eq_top_iff.mpr fun x _ => ?_
  refine mem_of_gens t ((Submodule.span k S).toSubalgebra hone hmul) ?_ ?_ ?_ ?_ x
  · rw [← rieffelGen_one_zero]
    exact hmem 1 0
  · have h := hmem (-1) 0
    simpa [rieffelGen] using h
  · rw [← rieffelGen_zero_one]
    exact hmem 0 1
  · have h := hmem 0 (-1)
    simpa [rieffelGen] using h

/-- Rieffel's rule at the complex parameter `t = i`, with a negative index:
`e_{1,0} e_{0,-1} = t⁻¹ e_{1,-1}`. -/
theorem rieffelGen_10_mul_0neg1_I :
    QuantumTorus.rieffelGen (Units.mk0 Complex.I Complex.I_ne_zero) 1 0 *
        QuantumTorus.rieffelGen (Units.mk0 Complex.I Complex.I_ne_zero) 0 (-1) =
      (((Units.mk0 Complex.I Complex.I_ne_zero)⁻¹ : ℂˣ) : ℂ) •
        QuantumTorus.rieffelGen (Units.mk0 Complex.I Complex.I_ne_zero) 1 (-1) := by
  have h := rieffelGen_mul (Units.mk0 Complex.I Complex.I_ne_zero) 1 0 0 (-1)
  simpa using h

end QuantumTorus.RieffelSanity

namespace QuantumTorus.InvariantSanity

open QuantumTorus.Sanity QuantumTorus.RieffelSanity

variable {k : Type*} [CommRing k] (t : kˣ)

/-- On units, the involution inverts `l`. -/
theorem unitsMap_theta_l : Units.map (theta t).toMonoidHom (l t) = (l t)⁻¹ :=
  Units.ext (by simp [theta, lift_l])

/-- On units, the involution inverts `m`. -/
theorem unitsMap_theta_m : Units.map (theta t).toMonoidHom (m t) = (m t)⁻¹ :=
  Units.ext (by simp [theta, lift_m])

/-- The involution on the monomials `m^p l^q`, as the source gives it:
`σ(m^p l^q) = m^(-p) l^(-q)`. -/
theorem theta_monomial (p q : ℤ) :
    theta t ((m t ^ p * l t ^ q : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
      ((m t ^ (-p) * l t ^ (-q) : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
  have h : Units.map (theta t).toMonoidHom (m t ^ p * l t ^ q) = m t ^ (-p) * l t ^ (-q) := by
    rw [map_mul, map_zpow, map_zpow, unitsMap_theta_l, unitsMap_theta_m, inv_zpow', inv_zpow']
  exact congrArg Units.val h

/-- The involution on Rieffel's generators: `σ(e_{p,q}) = e_{-p,-q}` for all integers. -/
theorem theta_rieffelGen (p q : ℤ) : theta t (rieffelGen t p q) = rieffelGen t (-p) (-q) := by
  have h : Units.map (theta t).toMonoidHom (l t ^ p * m t ^ q) = l t ^ (-p) * m t ^ (-q) := by
    rw [map_mul, map_zpow, map_zpow, unitsMap_theta_l, unitsMap_theta_m, inv_zpow', inv_zpow']
  rw [rieffelGen, rieffelGen, map_smul, neg_mul_neg]
  exact congrArg _ (congrArg Units.val h)

/-- The monomials `m^p l^q` span the quantum torus. -/
theorem span_range_monomial :
    Submodule.span k (Set.range fun pq : ℤ × ℤ =>
      ((m t ^ pq.1 * l t ^ pq.2 : (QuantumTorus k t)ˣ) : QuantumTorus k t)) = ⊤ := by
  refine eq_top_iff.mpr ?_
  rw [← span_range_rieffelGen t]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨p, q⟩, rfl⟩
  have hu : scalarUnit t ^ (-(p * q)) * (l t ^ p * m t ^ q) =
      scalarUnit t ^ (p * q) * (m t ^ q * l t ^ p) := by
    rw [l_zpow_mul_m_zpow, mul_assoc (scalarUnit t ^ (2 * (p * q))), ← mul_assoc, ← zpow_add]
    congr 2
    ring
  have h : rieffelGen t p q = ((t ^ (p * q) : kˣ) : k) •
      ((m t ^ q * l t ^ p : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
    rw [rieffelGen_eq_coe, hu, Units.val_mul, coe_scalarUnit_zpow, Algebra.smul_def]
  show rieffelGen t p q ∈ _
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(q, p), rfl⟩)

/-- The fixed subalgebra in the source's words, with no mention of the map: an element is
invariant exactly when some expression of it as a sum of monomials `m^p l^q` is unchanged by
negating all exponents. -/
theorem mem_invariantSubalgebra_iff (x : QuantumTorus k t) :
    x ∈ invariantSubalgebra t ↔ ∃ (s : Finset (ℤ × ℤ)) (c : ℤ × ℤ → k),
      x = ∑ i ∈ s, c i • ((m t ^ i.1 * l t ^ i.2 : (QuantumTorus k t)ˣ) : QuantumTorus k t) ∧
      x = ∑ i ∈ s, c i •
        ((m t ^ (-i.1) * l t ^ (-i.2) : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
  rw [invariantSubalgebra, AlgHom.mem_equalizer, AlgHom.id_apply]
  constructor
  · intro hx
    have hmem : x ∈ Submodule.span k (Set.range fun pq : ℤ × ℤ =>
        ((m t ^ pq.1 * l t ^ pq.2 : (QuantumTorus k t)ˣ) : QuantumTorus k t)) := by
      rw [span_range_monomial]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    simp only [Finsupp.sum] at hc
    refine ⟨c.support, c, hc.symm, ?_⟩
    have h := congrArg (theta t) hc
    simp only [map_sum, map_smul, theta_monomial] at h
    exact (h.trans hx).symm
  · rintro ⟨s, c, h1, h2⟩
    have h := congrArg (theta t) h1
    rw [map_sum] at h
    simp only [map_smul, theta_monomial] at h
    exact h.trans h2.symm

/-- The source's example: every symmetrised monomial `e_{p,q} + e_{-p,-q}` is invariant. -/
theorem rieffelGen_add_neg_mem_invariantSubalgebra (p q : ℤ) :
    rieffelGen t p q + rieffelGen t (-p) (-q) ∈ invariantSubalgebra t := by
  rw [invariantSubalgebra, AlgHom.mem_equalizer, AlgHom.id_apply, map_add, theta_rieffelGen,
    theta_rieffelGen, neg_neg, neg_neg, add_comm]

/-- The sum `l + l⁻¹` is invariant, although `l` is not. -/
theorem l_add_inv_mem_invariantSubalgebra :
    (l t : QuantumTorus k t) + ((l t)⁻¹ : (QuantumTorus k t)ˣ) ∈ invariantSubalgebra t := by
  have h := rieffelGen_add_neg_mem_invariantSubalgebra t 1 0
  simpa [rieffelGen] using h

/-- At `k = ℚ`, `t = 1`: `l + l⁻¹` is invariant; fails for the sign-twisted map
`m^p l^q ↦ (-1)^(p+q) m^(-p) l^(-q)`, which sends it to its negative. -/
theorem l_add_inv_mem_invariantSubalgebra_rat :
    (QuantumTorus.l (1 : ℚˣ) : QuantumTorus ℚ 1) +
        ((QuantumTorus.l (1 : ℚˣ))⁻¹ : (QuantumTorus ℚ 1)ˣ) ∈
      QuantumTorus.invariantSubalgebra (1 : ℚˣ) :=
  l_add_inv_mem_invariantSubalgebra 1

/-- Non-instance: over a nonzero ring the invariant subalgebra is proper. -/
theorem invariantSubalgebra_ne_top [Nontrivial k] : invariantSubalgebra t ≠ ⊤ := fun h =>
  l_not_mem_invariantSubalgebra t (h ▸ Algebra.mem_top)

/-- Where `2` is invertible, the invariant subalgebra is the span of the symmetrised monomials
`e_{p,q} + e_{-p,-q}`. -/
theorem toSubmodule_invariantSubalgebra [Invertible (2 : k)] :
    Subalgebra.toSubmodule (invariantSubalgebra t) = Submodule.span k
      (Set.range fun pq : ℤ × ℤ => rieffelGen t pq.1 pq.2 + rieffelGen t (-pq.1) (-pq.2)) := by
  refine le_antisymm (fun x hx => ?_) (Submodule.span_le.mpr ?_)
  · rw [Subalgebra.mem_toSubmodule, invariantSubalgebra, AlgHom.mem_equalizer,
      AlgHom.id_apply] at hx
    have hmem : x ∈ Submodule.span k (Set.range fun pq : ℤ × ℤ => rieffelGen t pq.1 pq.2) := by
      rw [span_range_rieffelGen]
      exact Submodule.mem_top
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hmem
    simp only [Finsupp.sum] at hc
    have h := congrArg (theta t) hc
    simp only [map_sum, map_smul, theta_rieffelGen] at h
    have hx2 : x = (⅟2 : k) • ∑ i ∈ c.support,
        c i • (rieffelGen t i.1 i.2 + rieffelGen t (-i.1) (-i.2)) := by
      simp only [smul_add, Finset.sum_add_distrib]
      rw [h, hc, hx, ← add_smul, ← two_mul, mul_invOf_self, one_smul]
    rw [hx2]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
  · rintro _ ⟨⟨p, q⟩, rfl⟩
    exact rieffelGen_add_neg_mem_invariantSubalgebra t p q

/-- The product-to-sum rule for symmetrised monomials, which shows that their span is closed
under multiplication: with `(p, q)_T = e_{p,q} + e_{-p,-q}`,
`(a, b)_T (c, d)_T = t^(ad - bc) (a + c, b + d)_T + t^(bc - ad) (a - c, b - d)_T`. -/
theorem symmetrised_mul (a b c d : ℤ) :
    (rieffelGen t a b + rieffelGen t (-a) (-b)) * (rieffelGen t c d + rieffelGen t (-c) (-d)) =
      ((t ^ (a * d - b * c) : kˣ) : k) •
          (rieffelGen t (a + c) (b + d) + rieffelGen t (-(a + c)) (-(b + d))) +
        ((t ^ (b * c - a * d) : kˣ) : k) •
          (rieffelGen t (a - c) (b - d) + rieffelGen t (-(a - c)) (-(b - d))) := by
  simp only [add_mul, mul_add, rieffelGen_mul, smul_add]
  have e1 : a * -d - b * -c = b * c - a * d := by ring
  have e2 : -a * d - -b * c = b * c - a * d := by ring
  have e3 : -a * -d - -b * -c = a * d - b * c := by ring
  have e4 : a + -c = a - c := by ring
  have e5 : b + -d = b - d := by ring
  have e6 : -a + c = -(a - c) := by ring
  have e7 : -b + d = -(b - d) := by ring
  have e8 : -a + -c = -(a + c) := by ring
  have e9 : -b + -d = -(b + d) := by ring
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]
  abel

/-- A model at `t = 2` over `ℚ`: the quantum torus acts on `ℤ → ℚ` with `e_{1,0} = l` the shift
and `e_{0,1} = m` the diagonal operator with entries `4^n`, as `lm = t² ml` demands; under
`lm = t⁻² ml` no such action exists. -/
theorem exists_algHom_rieffelGen_shift_diag_rat :
    ∃ f : QuantumTorus ℚ (Units.mk0 (2 : ℚ) two_ne_zero) →ₐ[ℚ] Module.End ℚ (ℤ → ℚ),
      f (rieffelGen (Units.mk0 (2 : ℚ) two_ne_zero) 1 0) = LinearMap.funLeft ℚ ℚ (· + 1) ∧
      f (rieffelGen (Units.mk0 (2 : ℚ) two_ne_zero) 0 1) =
        LinearMap.pi fun n : ℤ => (4 : ℚ) ^ n • LinearMap.proj n := by
  refine ⟨shiftRep _, ?_, ?_⟩
  · rw [rieffelGen_one_zero, shiftRep, lift_l]
    rfl
  · rw [rieffelGen_zero_one, shiftRep, lift_m]
    refine LinearMap.ext fun g => funext fun n => ?_
    simp [diagUnit, commScalar]
    left
    norm_num

end QuantumTorus.InvariantSanity

namespace QuantumTorus.LinkSanity

open QuantumTorus.Sanity QuantumTorus.RieffelSanity RotationAlgebra RotationAlgebra.Sanity

/-- Rieffel's rule for the operators on `ℓ²(ℤ²)`, for all integers:
`e_{p,q} e_{r,s} = t^(ps - qr) e_{p+r,q+s}` with `t = e^{πiθ}`. -/
theorem regularUnitary_mul (θ : ℝ) (p q r s : ℤ) :
    regularUnitary θ p q * regularUnitary θ r s =
      ((Circle.exp (Real.pi * θ) ^ (p * s - q * r) : Circle) : ℂ) •
        regularUnitary θ (p + r) (q + s) := by
  rw [regularUnitary, regularUnitary, regularUnitary, phaseShift_mul, smul_phaseShift]
  congr 1
  funext x
  simp only [Prod.fst_sub, Prod.snd_sub]
  rw [← zpow_add, ← zpow_add]
  congr 1
  ring

/-- The operator `e_{0,0}` is the identity. -/
theorem regularUnitary_zero_zero (θ : ℝ) : regularUnitary θ 0 0 = 1 := by
  ext f x
  simp [regularUnitary, phaseShift_apply, Prod.mk_zero_zero]

/-- The operator `e_{p,q}` as a unit, with inverse `e_{-p,-q}`. -/
noncomputable def opUnit (θ : ℝ) (p q : ℤ) : (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))ˣ where
  val := regularUnitary θ p q
  inv := regularUnitary θ (-p) (-q)
  val_inv := by
    rw [regularUnitary_mul, show p * -q - q * -p = 0 by ring, add_neg_cancel, add_neg_cancel,
      regularUnitary_zero_zero, zpow_zero, Circle.coe_one, one_smul]
  inv_val := by
    rw [regularUnitary_mul, show -p * q - -q * p = 0 by ring, neg_add_cancel, neg_add_cancel,
      regularUnitary_zero_zero, zpow_zero, Circle.coe_one, one_smul]

/-- Operators with proportional indices multiply by adding indices. -/
theorem opUnit_mul (θ : ℝ) (p q r s : ℤ) (h : p * s - q * r = 0) :
    opUnit θ p q * opUnit θ r s = opUnit θ (p + r) (q + s) :=
  Units.ext (by
    rw [Units.val_mul]
    show regularUnitary θ p q * regularUnitary θ r s = regularUnitary θ (p + r) (q + s)
    rw [regularUnitary_mul, h, zpow_zero, Circle.coe_one, one_smul])

/-- Powers of `e_{1,0}`. -/
theorem opUnit_one_zero_zpow (θ : ℝ) (p : ℤ) : opUnit θ 1 0 ^ p = opUnit θ p 0 := by
  let φ : Multiplicative ℤ →* (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))ˣ :=
    { toFun := fun n => opUnit θ n.toAdd 0
      map_one' := Units.ext (regularUnitary_zero_zero θ)
      map_mul' := fun a b => (opUnit_mul θ _ 0 _ 0 (by ring)).symm }
  have h := map_zpow φ (Multiplicative.ofAdd 1) p
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  exact h.symm

/-- Powers of `e_{0,1}`. -/
theorem opUnit_zero_one_zpow (θ : ℝ) (q : ℤ) : opUnit θ 0 1 ^ q = opUnit θ 0 q := by
  let φ : Multiplicative ℤ →* (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))ˣ :=
    { toFun := fun n => opUnit θ 0 n.toAdd
      map_one' := Units.ext (regularUnitary_zero_zero θ)
      map_mul' := fun a b => by
        have h := opUnit_mul θ 0 a.toAdd 0 b.toAdd (by ring)
        rw [add_zero] at h
        exact h.symm }
  have h := map_zpow φ (Multiplicative.ofAdd 1) q
  rw [← ofAdd_zsmul, smul_eq_mul, mul_one] at h
  exact h.symm

/-- The link with the operator model of the rotation algebra: for `t = e^{πiθ}` the quantum torus
over `ℂ` acts on `ℓ²(ℤ²)` by an algebra map that sends each `e_{p,q} = t^(-pq) l^p m^q` to the
operator `RotationAlgebra.regularUnitary θ p q`. -/
theorem exists_algHom_rieffelGen_eq_regularUnitary (θ : ℝ) :
    ∃ f : QuantumTorus ℂ (Units.mk0 (Circle.exp (Real.pi * θ) : ℂ) (Circle.coe_ne_zero _)) →ₐ[ℂ]
        (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)),
      ∀ p q : ℤ, f (rieffelGen _ p q) = regularUnitary θ p q := by
  set c : Circle := Circle.exp (Real.pi * θ) with hc
  set t : ℂˣ := Units.mk0 (c : ℂ) (Circle.coe_ne_zero _) with ht
  have hrel : ((opUnit θ 1 0 * opUnit θ 0 1 : (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))ˣ) :
      ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) = ((commScalar t : ℂˣ) : ℂ) •
        ((opUnit θ 0 1 * opUnit θ 1 0 : (ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ))ˣ) :
          ℓ²(ℤ × ℤ, ℂ) →L[ℂ] ℓ²(ℤ × ℤ, ℂ)) := by
    have h := regularUnitary_10_mul_01_eq_sq_smul θ
    simpa [commScalar, opUnit, ht, hc] using h
  refine ⟨lift t (opUnit θ 1 0) (opUnit θ 0 1) (by simpa using hrel), fun p q => ?_⟩
  set f := lift t (opUnit θ 1 0) (opUnit θ 0 1) (by simpa using hrel) with hf
  have hl : Units.map f.toMonoidHom (l t) = opUnit θ 1 0 := Units.ext (lift_l t _ _ _)
  have hm : Units.map f.toMonoidHom (m t) = opUnit θ 0 1 := Units.ext (lift_m t _ _ _)
  have hu : Units.map f.toMonoidHom (l t ^ p * m t ^ q) = opUnit θ p 0 * opUnit θ 0 q := by
    rw [map_mul, map_zpow, map_zpow, hl, hm, opUnit_one_zero_zpow, opUnit_zero_one_zpow]
  have hv : f ((l t ^ p * m t ^ q : (QuantumTorus ℂ t)ˣ) : QuantumTorus ℂ t) =
      ((c ^ (p * q) : Circle) : ℂ) • regularUnitary θ p q := by
    have h1 := congrArg Units.val hu
    rw [Units.val_mul] at h1
    have h2 : regularUnitary θ p 0 * regularUnitary θ 0 q =
        ((c ^ (p * q) : Circle) : ℂ) • regularUnitary θ p q := by
      rw [regularUnitary_mul, show p * q - 0 * 0 = p * q by ring, add_zero, zero_add]
    exact h1.trans h2
  rw [rieffelGen, map_smul, hv, smul_smul]
  have hc0 : (c : ℂ) ≠ 0 := Circle.coe_ne_zero c
  have hs : ((t ^ (-(p * q)) : ℂˣ) : ℂ) * ((c ^ (p * q) : Circle) : ℂ) = 1 := by
    rw [Units.val_zpow_eq_zpow_val, ht, Units.val_mk0, Circle.coe_zpow, zpow_neg,
      inv_mul_cancel₀ (zpow_ne_zero _ hc0)]
  rw [hs, one_smul]

end QuantumTorus.LinkSanity
