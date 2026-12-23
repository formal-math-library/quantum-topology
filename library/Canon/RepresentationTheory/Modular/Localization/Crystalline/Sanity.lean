import Canon.RepresentationTheory.Modular.Localization.Crystalline
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.NormNum

universe u

open LieRinehartAlgebra Polynomial TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace CrystallineSanity

section Action

variable {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- `∂ ↦ ∂ + ∂(g)`, the connection `d + dg` on `O_X` (the `D_X`-module `O_X · e^g`). -/
def twistLin (g : A) : Derivation k A A →ₗ[k] Module.End k A where
  toFun D :=
    { toFun := fun x => D x + D g * x
      map_add' := fun x y => by simp; ring
      map_smul' := fun r x => by simp [Algebra.smul_def]; ring }
  map_add' D E := by ext x; simp; ring
  map_smul' r D := by ext x; simp [Algebra.smul_def]; ring

/-- `D_X` acting on `O_X` through `d + dg`. -/
def twistAct (g : A) : Algebra.CrystallineDiffOp k A →ₐ[k] Module.End k A :=
  RingQuot.liftAlgHom k ⟨TensorAlgebra.lift k (LinearMap.mul k A ∘ₗ LinearMap.fst k A _ +
      twistLin g ∘ₗ LinearMap.snd k A _), fun x y h => by
    cases h with
    | one => ext z; simp
    | mul a b => ext z; simp; ring
    | smul a D => ext z; simp [twistLin]; ring
    | anchor D a => ext z; simp [twistLin]; ring
    | lie D E => ext z; simp [twistLin, Derivation.commutator_apply]; ring⟩

/-- A vector field acts by `twistLin`. -/
theorem twistAct_ofLie (g : A) (D : Derivation k A A) :
    twistAct g (Enveloping.ofLie k A _ D) = twistLin g D := by
  change RingQuot.liftAlgHom k _ (RingQuot.mkAlgHom k _ (TensorAlgebra.ι k (0, D))) = _
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]
  simp

/-- For `g = 0`, `twistLin` is the vector field itself. -/
theorem twistLin_zero (D : Derivation k A A) : twistLin (0 : A) D = (D : A →ₗ[k] A) := by
  ext x; simp [twistLin]

end Action

/-- `p = 0` in `𝔽_p[X]`. -/
theorem natCast_self_polynomial (p : ℕ) : ((p : ℕ) : (ZMod p)[X]) = 0 := by
  rw [← map_natCast (Polynomial.C : ZMod p →+* (ZMod p)[X]) p, ZMod.natCast_self, map_zero]

/-- In `D_{𝔸¹}`, `∂ x − x ∂ = 1`, the Weyl algebra relation.
Catalogue: rt-def-crystalline-differential-operators. -/
theorem crystallineDiffOp_weyl (k : Type*) [CommRing k] :
    Enveloping.ofLie k k[X] _ (derivative' : Derivation k k[X] k[X]) *
        Enveloping.ofFun k k[X] (Derivation k k[X] k[X]) X -
      Enveloping.ofFun k k[X] _ X * Enveloping.ofLie k k[X] _ derivative' = 1 := by
  have h := RingQuot.mkAlgHom_rel k (EnvelopingRel.anchor (k := k) (A := k[X])
    (derivative' : Derivation k k[X] k[X]) X)
  rw [map_mul, map_add, map_mul] at h
  change Enveloping.ofLie k k[X] _ (derivative' : Derivation k k[X] k[X]) *
      Enveloping.ofFun k k[X] (Derivation k k[X] k[X]) X =
    Enveloping.ofFun k k[X] (Derivation k k[X] k[X]) X *
      Enveloping.ofLie k k[X] _ (derivative' : Derivation k k[X] k[X]) +
      Enveloping.ofFun k k[X] (Derivation k k[X] k[X])
        ⁅(derivative' : Derivation k k[X] k[X]), (X : k[X])⁆ at h
  rw [h, add_sub_cancel_left]
  simp

/-- Degenerate: for `X = ∅` (`A = 0`), `D_X = 0`.
Catalogue: rt-def-crystalline-differential-operators. -/
theorem crystallineDiffOp_subsingleton (k A : Type*) [CommRing k] [CommRing A] [Algebra k A]
    [Subsingleton A] : Subsingleton (Algebra.CrystallineDiffOp k A) := by
  have h : (1 : Algebra.CrystallineDiffOp k A) = 0 := by
    rw [← map_one (Enveloping.ofFun k A (Derivation k A A)), Subsingleton.elim (1 : A) 0,
      map_zero]
  exact subsingleton_of_zero_eq_one h.symm

/-- Non-instance of the faithful (divided-power) operators: `∂^n ≠ 0` in `D_{𝔸¹}` for every `n`.
Catalogue: rt-def-crystalline-differential-operators. -/
theorem crystallineDiffOp_derivative_pow_ne_zero (k : Type*) [CommRing k] [Nontrivial k]
    (n : ℕ) : Enveloping.ofLie k k[X] _ (derivative' : Derivation k k[X] k[X]) ^ n ≠ 0 := by
  intro h
  have h1 (m : ℕ) : ((twistLin (X : k[X]) (derivative' : Derivation k k[X] k[X])) ^ m) 1 = 1 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Module.End.mul_apply, ih]; simp [twistLin]
  have h2 := congrArg (fun T => (twistAct (X : k[X]) T) 1) h
  simp only [map_pow, map_zero, LinearMap.zero_apply, twistAct_ofLie, h1] at h2
  exact one_ne_zero h2

/-- `(d/dx)^{[p]} = 0` on `𝔽_p[x]`.
Catalogue: rt-not-p-power-operation-vector-fields. -/
theorem pthPower_derivative (p : ℕ) [Fact p.Prime] :
    (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]).pthPower p
      (natCast_self_polynomial p) = 0 := by
  apply Polynomial.derivation_ext
  obtain ⟨q, hq⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := (Fact.out : p.Prime).two_le; omega⟩
  have h2 : (((derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) :
      (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X]) ^ (q + 2)) X = 0 := by
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply]; simp
  rw [← hq] at h2
  rw [Derivation.pthPower, Derivation.coe_mk']
  exact h2

/-- `(x d/dx)^{[p]} = x d/dx` on `𝔽_p[x]` (`x d/dx` fixes `x`).
Catalogue: rt-not-p-power-operation-vector-fields. -/
theorem pthPower_X_derivative (p : ℕ) [Fact p.Prime] :
    ((X : (ZMod p)[X]) • (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X])).pthPower p
      (natCast_self_polynomial p) =
        (X : (ZMod p)[X]) • (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) := by
  apply Polynomial.derivation_ext
  have hEX : (((X : (ZMod p)[X]) • (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) :
      Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X]) X = X := by
    simp
  have h (n : ℕ) : ((((X : (ZMod p)[X]) • (derivative' : Derivation (ZMod p) (ZMod p)[X]
      (ZMod p)[X]) : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) :
      (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X]) ^ n) X = X := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ, Module.End.mul_apply, hEX, ih]
  rw [Derivation.pthPower, Derivation.coe_mk', h p]
  exact hEX.symm

/-- Degenerate: `0^{[p]} = 0`.
Catalogue: rt-not-p-power-operation-vector-fields. -/
theorem pthPower_zero {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (p : ℕ)
    [Fact p.Prime] (hp : (p : A) = 0) : (0 : Derivation k A A).pthPower p hp = 0 := by
  ext a
  rw [Derivation.pthPower, Derivation.coe_mk', Derivation.coe_zero_linearMap,
    zero_pow (Fact.out : p.Prime).ne_zero, LinearMap.zero_apply, Derivation.zero_apply]

/-- Characterisation: `ι(∂) = ∂^p − ∂^{[p]}` acts by `0` on `O_X`.
Catalogue: rt-def-map-difference-p-th-power-maps-vector-fields. -/
theorem pthPowerSub_acts_zero {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (p : ℕ)
    [Fact p.Prime] (hp : (p : A) = 0) (D : Derivation k A A) :
    twistAct (0 : A) (Algebra.CrystallineDiffOp.pthPowerSub p hp D) = 0 := by
  rw [Algebra.CrystallineDiffOp.pthPowerSub, map_sub, map_pow, twistAct_ofLie, twistAct_ofLie,
    twistLin_zero, twistLin_zero, sub_eq_zero, Derivation.pthPower, Derivation.coe_mk'_linearMap]

/-- Non-instance: `ι(d/dx) = (d/dx)^p ≠ 0` in `D_{𝔸¹}` over `𝔽_p`.
Catalogue: rt-def-map-difference-p-th-power-maps-vector-fields. -/
theorem pthPowerSub_derivative_ne_zero (p : ℕ) [Fact p.Prime] :
    Algebra.CrystallineDiffOp.pthPowerSub p (natCast_self_polynomial p)
      (derivative' : Derivation (ZMod p) (ZMod p)[X] (ZMod p)[X]) ≠ 0 := by
  rw [Algebra.CrystallineDiffOp.pthPowerSub, pthPower_derivative, map_zero, sub_zero]
  exact crystallineDiffOp_derivative_pow_ne_zero (ZMod p) p

/-- Degenerate: `ι(0) = 0`.
Catalogue: rt-def-map-difference-p-th-power-maps-vector-fields. -/
theorem pthPowerSub_zero {k A : Type*} [CommRing k] [CommRing A] [Algebra k A] (p : ℕ)
    [Fact p.Prime] (hp : (p : A) = 0) :
    Algebra.CrystallineDiffOp.pthPowerSub (k := k) p hp 0 = 0 := by
  rw [Algebra.CrystallineDiffOp.pthPowerSub, pthPower_zero, map_zero,
    zero_pow (Fact.out : p.Prime).ne_zero, sub_zero]

section Twisted

variable {k A L H : Type*} [Field k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  [Module A L] [LieRingModule L A] [AddCommGroup H] [Module k H]

/-- Degenerate: a zero vertical field twisted by `λ(h) ≠ 0` forces `D^λ = 0`.
Catalogue: rt-not-twisted-sheaf-crystalline-differential-operators-d-p-partial. -/
theorem twistedEnveloping_subsingleton (χ : Module.Dual k H) (h : H) (hχ : χ h ≠ 0) :
    Subsingleton (TwistedEnveloping A (0 : H →ₗ[k] L) χ) := by
  have e := RingQuot.mkAlgHom_rel k (s := TwistedRel A (0 : H →ₗ[k] L) χ) ⟨h, rfl, rfl⟩
  rw [LinearMap.zero_apply, map_zero, map_zero, AlgHom.commutes] at e
  have h1 : (0 : TwistedEnveloping A (0 : H →ₗ[k] L) χ) = 1 := by
    calc (0 : TwistedEnveloping A (0 : H →ₗ[k] L) χ) = 0 * algebraMap k _ (χ h)⁻¹ :=
          (zero_mul _).symm
      _ = algebraMap k _ (χ h) * algebraMap k _ (χ h)⁻¹ := by rw [e]
      _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hχ, map_one]
  exact subsingleton_of_zero_eq_one h1

end Twisted

/-- Non-collapse: with no twist (`c = 0`, `λ = 0`), `D^λ = D_X ≠ 0` for `X = Spec A ≠ ∅`
(it acts on `O_X`).
Catalogue: rt-not-twisted-sheaf-crystalline-differential-operators-d-p-partial. -/
theorem twistedEnveloping_nontrivial (k A H : Type*) [Field k] [CommRing A] [Nontrivial A]
    [Algebra k A] [AddCommGroup H] [Module k H] :
    Nontrivial (TwistedEnveloping A (0 : H →ₗ[k] Derivation k A A) 0) := by
  let f := RingQuot.liftAlgHom k (s := TwistedRel A (0 : H →ₗ[k] Derivation k A A) 0)
    ⟨twistAct (k := k) (0 : A), fun u v ⟨h, hu, hv⟩ => by
      subst hu hv
      simp only [LinearMap.zero_apply, map_zero]⟩
  refine nontrivial_of_ne 1 0 fun h => ?_
  have h1 := congrArg (fun T => f T 1) h
  simp only [map_one, map_zero, Module.End.one_apply, LinearMap.zero_apply] at h1
  exact one_ne_zero h1

/-- `x ↦ -x` on the abelian Lie algebra `ℚ` (the adjoint action of `-1 ∈ {±1}`). -/
def negLieHom : ℚ →ₗ⁅ℚ⁆ ℚ where
  toFun x := -x
  map_add' x y := neg_add x y
  map_smul' r x := by simp
  map_lie' {x y} := by
    show -⁅x, y⁆ = ⁅-x, -y⁆
    simp only [LieRing.of_associative_ring_bracket]
    ring

/-- Non-instance: for `G = {±1}` acting on `𝔤 = ℚ` by `-1`, `x ∉ U(𝔤)^G` (so `U(𝔤)^G` is not the
centre, which is everything here).
Catalogue: rt-def-harish-chandra-part-center-u. -/
theorem iota_not_mem_harishChandraPart :
    UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ) ∉
      UniversalEnvelopingAlgebra.harishChandraPart (fun _ : Unit => negLieHom) := by
  intro h
  simp only [UniversalEnvelopingAlgebra.harishChandraPart, Algebra.mem_iInf,
    AlgHom.mem_equalizer] at h
  have h2 := congrArg (UniversalEnvelopingAlgebra.lift ℚ (LieHom.id : ℚ →ₗ⁅ℚ⁆ ℚ)) (h ())
  simp only [UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, AlgHom.id_apply,
    LieHom.id_apply] at h2
  change -(1 : ℚ) = 1 at h2
  norm_num at h2

/-- Characterisation: `x² ∈ U(𝔤)^G` for the same action (`(-x)² = x²`).
Catalogue: rt-def-harish-chandra-part-center-u. -/
theorem iota_sq_mem_harishChandraPart :
    UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ) * UniversalEnvelopingAlgebra.ι ℚ (1 : ℚ) ∈
      UniversalEnvelopingAlgebra.harishChandraPart (fun _ : Unit => negLieHom) := by
  simp only [UniversalEnvelopingAlgebra.harishChandraPart, Algebra.mem_iInf,
    AlgHom.mem_equalizer]
  intro _
  rw [map_mul, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, AlgHom.id_apply]
  change UniversalEnvelopingAlgebra.ι ℚ (-1 : ℚ) * UniversalEnvelopingAlgebra.ι ℚ (-1 : ℚ) = _
  rw [map_neg, neg_mul_neg]

section HC

variable {k L G : Type*} [CommRing k] [LieRing L] [LieAlgebra k L]

/-- `U(φ) = lift (ι ∘ φ)`, the algebra endomorphism of `U(L)` induced by `φ`. -/
theorem lift_comp_eq {φ : L →ₗ⁅k⁆ L}
    {f : UniversalEnvelopingAlgebra k L →ₐ[k] UniversalEnvelopingAlgebra k L}
    (h : ∀ x, f (UniversalEnvelopingAlgebra.ι k x) = UniversalEnvelopingAlgebra.ι k (φ x)) :
    UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp φ) = f := by
  refine UniversalEnvelopingAlgebra.hom_ext k (LieHom.ext fun x => ?_)
  simp only [LieHom.coe_comp, Function.comp_apply, AlgHom.coe_toLieHom,
    UniversalEnvelopingAlgebra.lift_ι_apply, h]

/-- Degenerate: the trivial family (`Ad g = id` for all `g`, e.g. `G` trivial) gives `⊤`.
Catalogue: rt-def-harish-chandra-part-center-u. -/
theorem harishChandraPart_id :
    UniversalEnvelopingAlgebra.harishChandraPart (fun _ : G => (LieHom.id : L →ₗ⁅k⁆ L)) = ⊤ := by
  refine eq_top_iff.2 fun u _ => ?_
  simp only [UniversalEnvelopingAlgebra.harishChandraPart, Algebra.mem_iInf,
    AlgHom.mem_equalizer]
  intro _
  rw [lift_comp_eq (f := AlgHom.id k _) fun x => rfl]

/-- Characterisation: for an action of a monoid `G` on `U(L)` by algebra maps extending `Ad`,
`harishChandraPart Ad` is Mathlib's `FixedPoints.subalgebra`.
Catalogue: rt-def-harish-chandra-part-center-u. -/
theorem harishChandraPart_eq_fixedPoints [Monoid G]
    [MulSemiringAction G (UniversalEnvelopingAlgebra k L)]
    [SMulCommClass G k (UniversalEnvelopingAlgebra k L)] (Ad : G → L →ₗ⁅k⁆ L)
    (hAd : ∀ g x, g • UniversalEnvelopingAlgebra.ι k x =
      UniversalEnvelopingAlgebra.ι k (Ad g x)) :
    UniversalEnvelopingAlgebra.harishChandraPart Ad =
      FixedPoints.subalgebra k (UniversalEnvelopingAlgebra k L) G := by
  ext u
  simp only [UniversalEnvelopingAlgebra.harishChandraPart, Algebra.mem_iInf,
    AlgHom.mem_equalizer, AlgHom.id_apply]
  change _ ↔ ∀ g : G, g • u = u
  refine forall_congr' fun g => ?_
  rw [lift_comp_eq (f := MulSemiringAction.toAlgHom k _ g) (hAd g),
    MulSemiringAction.toAlgHom_apply]

/-- The action of `G` on `U(L)` induced by `Ad : G → End_Lie(L)` multiplicative. -/
abbrev adAction [Monoid G] (Ad : G → L →ₗ⁅k⁆ L) (h1 : Ad 1 = LieHom.id)
    (hmul : ∀ g h, Ad (g * h) = (Ad g).comp (Ad h)) :
    MulSemiringAction G (UniversalEnvelopingAlgebra k L) where
  smul g u := UniversalEnvelopingAlgebra.lift k ((UniversalEnvelopingAlgebra.ι k).comp (Ad g)) u
  one_smul u := by
    change UniversalEnvelopingAlgebra.lift k _ u = u
    rw [lift_comp_eq (f := AlgHom.id k _) fun x => by rw [h1]; rfl, AlgHom.id_apply]
  mul_smul g h u := by
    change UniversalEnvelopingAlgebra.lift k _ u = UniversalEnvelopingAlgebra.lift k _
      (UniversalEnvelopingAlgebra.lift k _ u)
    rw [← AlgHom.comp_apply, lift_comp_eq (f := (UniversalEnvelopingAlgebra.lift k
      ((UniversalEnvelopingAlgebra.ι k).comp (Ad g))).comp (UniversalEnvelopingAlgebra.lift k
      ((UniversalEnvelopingAlgebra.ι k).comp (Ad h)))) fun x => by
        simp only [AlgHom.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply,
          hmul]]
  smul_zero g := map_zero _
  smul_add g := map_add _
  smul_one g := map_one _
  smul_mul g := map_mul _

/-- Characterisation: for a monoid `G` acting on `L` by `Ad` (`Ad 1 = id`,
`Ad (g h) = Ad g ∘ Ad h`), `harishChandraPart Ad` is `FixedPoints.subalgebra` of the induced action.
Catalogue: rt-def-harish-chandra-part-center-u. -/
theorem harishChandraPart_eq_fixedPoints_adAction [Monoid G] (Ad : G → L →ₗ⁅k⁆ L)
    (h1 : Ad 1 = LieHom.id) (hmul : ∀ g h, Ad (g * h) = (Ad g).comp (Ad h)) :
    letI := adAction Ad h1 hmul
    letI : SMulCommClass G k (UniversalEnvelopingAlgebra k L) :=
      ⟨fun g r u => map_smul (UniversalEnvelopingAlgebra.lift k
        ((UniversalEnvelopingAlgebra.ι k).comp (Ad g))) r u⟩
    UniversalEnvelopingAlgebra.harishChandraPart Ad =
      FixedPoints.subalgebra k (UniversalEnvelopingAlgebra k L) G :=
  letI := adAction Ad h1 hmul
  letI : SMulCommClass G k (UniversalEnvelopingAlgebra k L) :=
    ⟨fun g r u => map_smul (UniversalEnvelopingAlgebra.lift k
      ((UniversalEnvelopingAlgebra.ι k).comp (Ad g))) r u⟩
  harishChandraPart_eq_fixedPoints Ad fun _ x => UniversalEnvelopingAlgebra.lift_ι_apply k _ x

end HC

section Unramified

open RootPairing

variable {I M N : Type*} [Fintype I] [AddCommGroup M] [AddCommGroup N] {P : RootPairing I ℤ M N}
  (b : P.Base) (k : Type*) [Field k]

/-- `⟨ρ, α_j^∨⟩ = 1` for a simple root `α_j` of a reduced root pairing (`s_j` permutes the
positive roots other than `α_j`). -/
theorem rhoPairing_eq_one_of_mem_support [P.IsReduced] {j : I} (hj : j ∈ b.support) :
    b.rhoPairing j = 1 := by
  classical
  have hjpos : b.IsPos j := b.isPos_of_mem_support hj
  have hσj : ¬ b.IsPos (P.reflectionPerm j j) := by
    have h1 : b.height (P.reflectionPerm j j) = -b.height j := b.height_reflectionPerm_self j
    rw [Base.isPos_iff, h1]
    have := (Base.isPos_iff b).1 hjpos
    omega
  set T := (Finset.univ.filter b.IsPos).erase j
  have hT : ∀ i ∈ T, P.reflectionPerm j i ∈ T := by
    intro i hi
    obtain ⟨hij, hi⟩ := Finset.mem_erase.1 hi
    have hpos := (Finset.mem_filter.1 hi).2
    refine Finset.mem_erase.2 ⟨fun h => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _,
      hpos.reflectionPerm hj hij⟩⟩
    have h' : i = P.reflectionPerm j j :=
      (P.reflectionPerm_self j i).symm.trans (congrArg (P.reflectionPerm j) h)
    exact hσj (h' ▸ hpos)
  have hsum : ∑ i ∈ T, P.pairing i j = -∑ i ∈ T, P.pairing i j := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij' (fun i _ => P.reflectionPerm j i) (fun i _ => P.reflectionPerm j i)
      hT hT (fun i _ => reflectionPerm_self _ _ _) (fun i _ => reflectionPerm_self _ _ _) ?_
    intro i _
    rw [← pairing_reflectionPerm, pairing_reflectionPerm_self_right, neg_neg]
  have h0 : ∑ i ∈ T, P.pairing i j = 0 := by omega
  rw [Base.rhoPairing, ← Finset.add_sum_erase _ _
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, hjpos⟩), h0, pairing_same]
  rfl

/-- Non-instance: for a reduced root pairing the weight `0` is ramified as soon as there is a
simple root (`⟨0 + ρ, α_i^∨⟩ = 1 ≠ 0` and `⟨0, α_i^∨⟩ ∈ 𝔽_p`).
Catalogue: rt-def-unramified-harish-chandra-characters-algebra-z-unr. -/
theorem zero_not_mem_unramifiedWeights [P.IsReduced] {i : I} (hi : i ∈ b.support) :
    (0 : N →+ k) ∉ b.unramifiedWeights k := by
  intro h
  rw [Base.unramifiedWeights, Set.mem_ofPred_eq, Base.IsUnramified] at h
  rcases h i with h1 | h1
  · rw [AddMonoidHom.zero_apply, zero_add, rhoPairing_eq_one_of_mem_support b hi,
      Int.cast_one] at h1
    exact one_ne_zero h1
  · exact h1 ⟨0, Int.cast_zero⟩

end Unramified

section SL2

/-- The root datum of `SL₂`: weights `Dual ℤ ℤ`, coweights `ℤ`, roots `±2`, coroots
`±1`. -/
def sl2 : RootPairing Bool ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := LinearMap.id
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.id
  root := ⟨fun b => if b then 2 • LinearMap.id else -(2 • LinearMap.id), by
    intro a b h
    cases a <;> cases b <;>
      first | rfl | (have := LinearMap.congr_fun h 1; revert this; decide)⟩
  coroot := ⟨fun b => if b then 1 else -1, by
    intro a b h
    cases a <;> cases b <;> first | rfl | (revert h; decide)⟩
  root_coroot_two i := by cases i <;> rfl
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> ext <;> rfl
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;> rfl

/-- The simple coroot of `SL₂`. -/
theorem sl2_coroot_true : sl2.coroot true = 1 := rfl

/-- The negative coroot of `SL₂`. -/
theorem sl2_coroot_false : sl2.coroot false = -1 := rfl

/-- The base `{α}` of the `SL₂` root datum. -/
def sl2Base : sl2.Base where
  support := {true}
  linearIndepOn_root := by
    simpa only [Finset.coe_singleton, linearIndepOn_singleton_iff, ne_eq]
      using LinearIndepOn.singleton (R := ℤ) (v := sl2.root) (i := true) (sl2.ne_zero true)
  linearIndepOn_coroot := by
    simpa only [Finset.coe_singleton, linearIndepOn_singleton_iff, ne_eq]
      using LinearIndepOn.singleton (R := ℤ) (v := sl2.coroot) (i := true) (sl2.ne_zero' true)
  root_mem_or_neg_mem i := by
    cases i
    · right
      have h : -sl2.root false = sl2.root true := by ext; rfl
      rw [h]
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))
    · left
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))
  coroot_mem_or_neg_mem i := by
    cases i
    · right
      have h : -sl2.coroot false = sl2.coroot true := rfl
      rw [h]
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))
    · left
      exact AddSubmonoid.subset_closure (Set.mem_image_of_mem _
        (by simp only [Finset.coe_singleton, Set.mem_singleton_iff]))

/-- The positive roots of `SL₂` are `{α}`. -/
theorem sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter Bool sl2Base.IsPos d Finset.univ = {true} := by
  have ht : sl2Base.IsPos true := sl2Base.isPos_of_mem_support (Finset.mem_singleton_self _)
  have hf : ¬ sl2Base.IsPos false := by
    rw [RootPairing.Base.isPos_iff, RootPairing.Base.height_eq_sum (b := sl2Base)
      (f := fun _ => -1) (show sl2.root false = ∑ j ∈ {true}, (-1 : ℤ) • sl2.root j by
        ext; rfl)]
    decide
  ext i
  cases i <;>
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, ht, hf,
      Bool.false_eq_true]

/-- `⟨ρ, α^∨⟩ = 1` for `SL₂`. -/
theorem sl2Base_rhoPairing_true : sl2Base.rhoPairing true = 1 := by
  rw [RootPairing.Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton]
  rfl

/-- `⟨ρ, -α^∨⟩ = -1` for `SL₂`. -/
theorem sl2Base_rhoPairing_false : sl2Base.rhoPairing false = -1 := by
  rw [RootPairing.Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton]
  rfl

/-- Degenerate: with no roots (a torus) every weight is unramified.
Catalogue: rt-def-unramified-harish-chandra-characters-algebra-z-unr. -/
theorem unramifiedWeights_of_isEmpty {I M N : Type*} [Fintype I] [AddCommGroup M]
    [AddCommGroup N] [IsEmpty I] {P : RootPairing I ℤ M N} (b : P.Base) (k : Type*) [Field k] :
    b.unramifiedWeights k = Set.univ :=
  Set.eq_univ_of_forall fun _ α => isEmptyElim α

/-- For `SL₂` over `𝔽_p`, `χ` with `χ(α^∨) = c` is unramified iff `c = -1`.
Catalogue: rt-def-unramified-harish-chandra-characters-algebra-z-unr. -/
theorem sl2_mem_unramifiedWeights_iff (p : ℕ) [Fact p.Prime] (χ : ℤ →+ ZMod p) :
    χ ∈ sl2Base.unramifiedWeights (ZMod p) ↔ χ 1 = -1 := by
  have hint (c : ZMod p) : c ∈ Set.range (Int.cast : ℤ → ZMod p) := ZMod.intCast_surjective c
  rw [RootPairing.Base.unramifiedWeights, Set.mem_ofPred_eq, RootPairing.Base.IsUnramified]
  constructor
  · intro h
    rcases h true with h1 | h1
    · rw [sl2_coroot_true, sl2Base_rhoPairing_true, Int.cast_one] at h1
      exact eq_neg_of_add_eq_zero_left h1
    · exact absurd (hint _) h1
  · intro h b
    left
    cases b
    · rw [sl2_coroot_false, sl2Base_rhoPairing_false, map_neg, h, Int.cast_neg, Int.cast_one,
        neg_neg, add_neg_cancel]
    · rw [sl2_coroot_true, sl2Base_rhoPairing_true, h, Int.cast_one, neg_add_cancel]

/-- Characterisation: for `SL₂` over `ℚ`, the weight `χ(α^∨) = 1/2` (not in the image of `ℤ`) is
unramified.
Catalogue: rt-def-unramified-harish-chandra-characters-algebra-z-unr. -/
theorem sl2_half_mem_unramifiedWeights :
    zmultiplesHom ℚ (1 / 2 : ℚ) ∈ sl2Base.unramifiedWeights ℚ := by
  intro b
  right
  rintro ⟨n, hn⟩
  cases b
  · rw [sl2_coroot_false, zmultiplesHom_apply, zsmul_eq_mul] at hn
    have h : ((2 * n : ℤ) : ℚ) = ((-1 : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_injective h
    omega
  · rw [sl2_coroot_true, zmultiplesHom_apply, zsmul_eq_mul] at hn
    have h : ((2 * n : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_injective h
    omega

end SL2

/-- Degenerate: over the zero ring (`C = 0`) there are no simple modules, `I_e = ∅`.
Catalogue: rt-def-index-set-i-e-irreducible-modules-central-character-e. -/
theorem fiberSimpleClasses_isEmpty (R Og A Oe : Type) [CommRing R] [CommRing Og] [Ring A]
    [CommRing Oe] [Algebra R Og] [Algebra Og A] [Algebra R A] [IsScalarTower R Og A]
    [Algebra Og Oe] : IsEmpty (Algebra.FiberSimpleClasses R Og A Oe PUnit.{1}) := by
  refine ⟨fun q => ?_⟩
  obtain ⟨⟨J, hJ⟩⟩ := q
  have h01 : (0 : (A ⊗[Og] Oe) ⊗[R] PUnit.{1}) = 1 := by
    rw [Algebra.TensorProduct.one_def, show (1 : PUnit.{1}) = 0 from rfl, TensorProduct.tmul_zero]
  have := subsingleton_of_zero_eq_one h01
  exact hJ.ne_top (eq_top_iff.2 fun x _ => by rw [Subsingleton.elim x 0]; exact zero_mem J)

/-- A ring isomorphic to a field has `⊥` as its only maximal ideal. -/
theorem maximal_eq_bot_of_ringEquiv {B K : Type*} [Ring B] [Field K] (e : B ≃+* K)
    (J : Ideal B) (hJ : J.IsMaximal) : J = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  by_contra h0
  have hx' : e x ≠ 0 := fun h => h0 (e.injective (h.trans (map_zero e).symm))
  have hu : IsUnit x := by
    have := (isUnit_iff_ne_zero.2 hx').map e.symm
    rwa [RingEquiv.symm_apply_apply] at this
  exact hJ.ne_top (Ideal.eq_top_of_isUnit_mem (I := J) hx hu)

/-- Degenerate: over a field (`A = O(g) = O_e = R = C = K`) there is at most one class.
Catalogue: rt-def-index-set-i-e-irreducible-modules-central-character-e. -/
theorem fiberSimpleClasses_field_subsingleton (K : Type) [Field K] :
    Subsingleton (Algebra.FiberSimpleClasses K K K K K) := by
  let e : (K ⊗[K] K) ⊗[K] K ≃ₐ[K] K :=
    (Algebra.TensorProduct.rid K K (K ⊗[K] K)).trans (Algebra.TensorProduct.lid K K)
  refine ⟨fun q₁ q₂ => ?_⟩
  obtain ⟨⟨J₁, h₁⟩⟩ := q₁
  obtain ⟨⟨J₂, h₂⟩⟩ := q₂
  obtain rfl := maximal_eq_bot_of_ringEquiv e.toRingEquiv J₁ h₁
  obtain rfl := maximal_eq_bot_of_ringEquiv e.toRingEquiv J₂ h₂
  rfl

/-- Degenerate: over a field there is a simple module, so `I_e` has exactly one element.
Catalogue: rt-def-index-set-i-e-irreducible-modules-central-character-e. -/
theorem fiberSimpleClasses_field_nonempty (K : Type) [Field K] :
    Nonempty (Algebra.FiberSimpleClasses K K K K K) := by
  let e : (K ⊗[K] K) ⊗[K] K ≃ₐ[K] K :=
    (Algebra.TensorProduct.rid K K (K ⊗[K] K)).trans (Algebra.TensorProduct.lid K K)
  have : Nontrivial ((K ⊗[K] K) ⊗[K] K) := e.symm.injective.nontrivial
  obtain ⟨J, hJ⟩ := Ideal.exists_maximal ((K ⊗[K] K) ⊗[K] K)
  exact ⟨Quot.mk _ ⟨J, hJ⟩⟩

end CrystallineSanity
