/-
Tests for the simply connected De Concini–Kac algebra.
-/
import Canon.Lemmas.FurtherNotions.DeConciniProcesi.Specialisation
import Canon.Lemmas.QuantumGroup.DCK.LCenterBasis
import Canon.Lemmas.QuantumGroup.DCK.SimplyConnected
import Canon.Lemmas.QuantumGroup.DCK.SimplyConnectedPresented
import Canon.Lemmas.QuantumGroup.DeConciniKacFormRep
import Canon.Lemmas.QuantumGroup.SimplyConnectedSpecializationCharacters
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Published3.QuantumGroup.BraidAutomorphism
import Canon.QuantumGroup.SimplyConnectedSpecialization
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Tests for the simply connected De Concini–Kac algebra

* The condition on `ζ`: the order of `ζ ^ 2` is infinite or greater than every symmetrizer.
* The form: the elements `(K_i - K_i⁻¹) / (q_i - q_i⁻¹)` lie in the algebra over `k[q, q⁻¹]` that
  the `E_i`, the `F_i` and the `K_λ` generate.
* The reduction: every element is a class, the class of `q` is `ζ`, the kernel consists of the
  multiples of `q - ζ`, and the algebra is the tensor product of the form with `k` over `k[q, q⁻¹]`.
* The form of De Concini and Procesi has the same specialisation in finite type.
* The relations at `ζ` between the classes of the `E_i`, the `F_i` and the `K_λ`, which generate.
  In finite type, at roots of unity of odd order `l > 3` prime to the symmetrizers, the algebra is
  the simply connected quantum group at `q = ζ`.
* The form of the root lattice: in finite type its specialisation is a subalgebra, which contains
  `K_λ` only for `λ` in the root lattice and whose products with the `K_λ` span the algebra.  The
  `K_λ` are linearly independent there, and `E_i` and `F_i` do not commute.
* Representations: in type `A₁` a three-dimensional one at every `ζ`.  The characters of the weight
  lattice with the values `1` and `-1` at the simple roots extend; in type `A₁` over the complex
  numbers there are four.
-/

noncomputable section

namespace QuantumGroup.SimplyConnectedSpecializationSanity

open Published3.QuantumGroup (braidAut existsUnique_isBraidAut)
open Uq
open Uq.simplyConnectedSpecialization (mk ofAdjoint ofAdjoint_E ofAdjoint_F ofAdjoint_K
  ofAdjoint_injective)
open scoped TensorProduct

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)
  (hζ : ∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1)

/-! ### The condition on `ζ` -/

/-- The condition says that the order of `ζ ^ 2` is infinite or greater than every symmetrizer.  In
particular it excludes `ζ = 1`. -/
theorem forall_pow_ne_one_iff :
    (∀ i n, 0 < n → n ≤ C.d i → ζ ^ (2 * n) ≠ 1) ↔
      ∀ i, orderOf (ζ ^ 2) = 0 ∨ C.d i < orderOf (ζ ^ 2) := by
  simp only [pow_mul]
  refine forall_congr' fun i => ⟨fun h => ?_, fun h n hn hle h1 => ?_⟩
  · by_contra! h0
    exact h _ (Nat.pos_of_ne_zero h0.1) h0.2 (pow_orderOf_eq_one _)
  · have h2 := orderOf_dvd_of_pow_eq_one h1
    rcases h with h | h
    · exact hn.ne' (Nat.eq_zero_of_zero_dvd (h ▸ h2))
    · exact absurd (Nat.le_of_dvd hn h2) (by omega)

include hζ in
/-- So no `ζ ^ (2 * d_i)` is `1`: the condition under which the source finds the same specialisation
for the De Concini–Kac form and for that of De Concini and Procesi. -/
theorem pow_two_mul_d_ne_one (i : I) : ζ ^ (2 * C.d i) ≠ 1 :=
  hζ i _ (C.d_pos i) le_rfl

/-! ### The form and its reduction -/

/-- The element `L_i = (K_i - K_i⁻¹) / (q_i - q_i⁻¹)` of the simply connected quantum group over
`k(q)`, where `K_i = K_(α_i)`. -/
def torusBracket (i : I) : C.simplyConnectedQuantumGroup (RatFunc k) (genericParameter k) :=
  (((genericParameter k ^ C.d i : (RatFunc k)ˣ) : RatFunc k) -
      ((genericParameter k ^ C.d i)⁻¹ : (RatFunc k)ˣ))⁻¹ •
    (CartanDatum.simplyConnectedQuantumGroup.K C (RatFunc k) _ (fun j => C.cartan j i) -
      CartanDatum.simplyConnectedQuantumGroup.K C (RatFunc k) _ (-fun j => C.cartan j i))

/-- The elements `L_i` are no further generators of the form: with them the `E_i`, `F_i` and
`K_λ` generate the same algebra over `k[q, q⁻¹]`. -/
theorem adjoin_generators_torusBracket :
    Algebra.adjoin (laurentSubalgebra k k)
        (Set.range (CartanDatum.simplyConnectedQuantumGroup.E C (RatFunc k) (genericParameter k)) ∪
          Set.range (CartanDatum.simplyConnectedQuantumGroup.F C (RatFunc k) _) ∪
          Set.range (CartanDatum.simplyConnectedQuantumGroup.K C (RatFunc k) _) ∪
          Set.range (torusBracket k C)) =
      Uq.deConciniKacForm k k C.weightDatum := by
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_mono Set.subset_union_left)
  rintro _ (h | ⟨i, rfl⟩)
  · exact Algebra.subset_adjoin h
  · have hE : Uq.E _ _ C.weightDatum i ∈ Uq.deConciniKacForm k k C.weightDatum :=
      E_mem_deConciniKacFormBase k C.weightDatum i
    have hF : Uq.F _ _ C.weightDatum i ∈ Uq.deConciniKacForm k k C.weightDatum :=
      F_mem_deConciniKacFormBase k C.weightDatum i
    have h := sub_mem (mul_mem hE hF) (mul_mem hF hE)
    rwa [Uq.E_mul_F_sub] at h

/-- Every element is the class of an element of the form. -/
theorem mk_surjective : Function.Surjective (mk k C ζ hζ) :=
  simplyConnectedSpecialization.mk_surjective k C ζ hζ

/-- The class of `q` is the scalar `ζ`. -/
theorem mk_parameter :
    mk k C ζ hζ (deConciniKacParameter k C.weightDatum) =
      algebraMap k (simplyConnectedSpecialization k C ζ hζ) (ζ : k) :=
  simplyConnectedSpecialization.mk_parameter k C ζ hζ

/-- The kernel of the reduction consists of the multiples of `q - ζ`. -/
theorem mk_eq_zero_iff (x : deConciniKacFormBase k C.weightDatum) :
    mk k C ζ hζ x = 0 ↔
      ∃ y, x = (deConciniKacParameter k C.weightDatum - algebraMap k _ (ζ : k)) * y := by
  rw [← map_zero (mk k C ζ hζ), simplyConnectedSpecialization.mk_eq_mk_iff, sub_zero]

/-- The algebra is `U_A ⊗_A k` for the form `U_A` over `A = k[q, q⁻¹]`, where `q` acts on `k` as
`ζ`. -/
theorem nonempty_algEquiv_tensorProduct :
    ∃ ev : laurentSubalgebra k k →ₐ[k] k, (∀ x, x.1 = RatFunc.X → ev x = ζ) ∧
      letI : Algebra (laurentSubalgebra k k) k := ev.toRingHom.toAlgebra
      ∃ e : (k ⊗[laurentSubalgebra k k] Uq.deConciniKacForm k k C.weightDatum) ≃ₐ[k]
          simplyConnectedSpecialization k C ζ hζ,
        ∀ x : Uq.deConciniKacForm k k C.weightDatum, e (1 ⊗ₜ x) = mk k C ζ hζ x := by
  let ev := deConciniKacSpecialization.evalAt k ζ
  refine ⟨ev, fun x hx => ?_, ?_⟩
  · rw [show x = ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩ from Subtype.ext hx]
    exact adjoinUnitEval_unit _ RatFunc.transcendental_X ζ
  let _ : Algebra (laurentSubalgebra k k) k := ev.toRingHom.toAlgebra
  let _ : Algebra (laurentSubalgebra k k) (simplyConnectedSpecialization k C ζ hζ) :=
    ((algebraMap k _).comp ev.toRingHom).toAlgebra' fun c x => Algebra.commutes (ev c) x
  have : IsScalarTower (laurentSubalgebra k k) k (simplyConnectedSpecialization k C ζ hζ) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let g : Uq.deConciniKacForm k k C.weightDatum →ₐ[laurentSubalgebra k k]
      simplyConnectedSpecialization k C ζ hζ :=
    { (mk k C ζ hζ).toRingHom with
      commutes' := fun c => simplyConnectedSpecialization.mk_scalar k C ζ hζ c }
  let F : (k ⊗[laurentSubalgebra k k] Uq.deConciniKacForm k k C.weightDatum) →ₐ[k]
      simplyConnectedSpecialization k C ζ hζ :=
    Algebra.TensorProduct.lift (Algebra.ofId k _) g fun a x => Algebra.commutes a (g x)
  have hs : ∀ c : laurentSubalgebra k k, (1 : k) ⊗ₜ[laurentSubalgebra k k]
      (algebraMap _ (Uq.deConciniKacForm k k C.weightDatum) c) =
      ev c ⊗ₜ[laurentSubalgebra k k] (1 : Uq.deConciniKacForm k k C.weightDatum) := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rfl
  let f : deConciniKacFormBase k C.weightDatum →ₐ[k]
      (k ⊗[laurentSubalgebra k k] Uq.deConciniKacForm k k C.weightDatum) :=
    { (Algebra.TensorProduct.includeRight : Uq.deConciniKacForm k k C.weightDatum
        →ₐ[laurentSubalgebra k k] _).toRingHom with
      commutes' := fun r => (hs (algebraMap k _ r)).trans
        (congrArg (· ⊗ₜ[laurentSubalgebra k k] (1 : Uq.deConciniKacForm k k C.weightDatum))
          (ev.commutes r)) }
  obtain ⟨G, hG, -⟩ := simplyConnectedSpecialization.existsUnique_lift k C ζ hζ f
    ((hs ⟨_, Algebra.subset_adjoin (Set.mem_insert _ _)⟩).trans
      (congrArg (· ⊗ₜ[laurentSubalgebra k k] (1 : Uq.deConciniKacForm k k C.weightDatum))
        (adjoinUnitEval_unit _ RatFunc.transcendental_X ζ)))
  have hG' : ∀ x, G (mk k C ζ hζ x) = f x := fun x => DFunLike.congr_fun hG x
  have hF : ∀ x : Uq.deConciniKacForm k k C.weightDatum, F (1 ⊗ₜ x) = mk k C ζ hζ x := fun x =>
    (Algebra.TensorProduct.lift_tmul _ _ _ 1 x).trans (by rw [map_one, one_mul]; rfl)
  refine ⟨AlgEquiv.ofAlgHom F G ?_ ?_, hF⟩
  · refine AlgHom.ext fun y => ?_
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ y
    exact (congrArg F (hG' x)).trans (hF x)
  · refine AlgHom.ext fun y => ?_
    induction y with
    | zero => simp
    | add y z hy hz => rw [map_add, hy, hz, map_add]
    | tmul a x =>
      have e : a ⊗ₜ[laurentSubalgebra k k] x = a • ((1 : k) ⊗ₜ[laurentSubalgebra k k] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [e, map_smul, map_smul]
      exact congrArg (a • ·) ((congrArg G (hF x)).trans (hG' x))

/-! ### The form of De Concini and Procesi -/

/-- The simply connected quantum group over `k(q)`. -/
abbrev Generic : Type _ :=
  C.simplyConnectedQuantumGroup (RatFunc k) (genericParameter k)

/-- The value `t ^ (d_i) - t ^ (-d_i)` of `q_i - q_i⁻¹` at `q = t`. -/
abbrev gap {K : Type*} [Field K] (t : Kˣ) (i : I) : K :=
  ((t ^ C.d i : Kˣ) : K) - ((t ^ C.d i)⁻¹ : Kˣ)

/-- `T` is the family of Lusztig's braid automorphisms, extended to the simply connected quantum
group by `K_λ ↦ K_(s_i λ)`. -/
def IsLusztigBraid [Fintype I] [DecidableEq I] (hC : C.IsFiniteType)
    (T : I → Generic k C ≃ₐ[RatFunc k] Generic k C) : Prop :=
  (∀ i x, T i (ofRootLattice _ _ x) =
    ofRootLattice _ _ (braidAut _ _ hC genericParameter_not_root i x)) ∧
  ∀ i x, T i (Uq.K _ _ _ x) = Uq.K _ _ _ (C.simpleReflection i x)

/-- `S` is the form of De Concini and Procesi: the smallest algebra over `k[q, q⁻¹]` that contains
the `K_λ`, the `(q_i - q_i⁻¹) E_i` and the `(q_i - q_i⁻¹) F_i` and that the `T_i` preserve. -/
def IsDeConciniProcesiForm (T : I → Generic k C ≃ₐ[RatFunc k] Generic k C)
    (S : Subalgebra (laurentSubalgebra k k) (Generic k C)) : Prop :=
  IsLeast {S | (∀ i, gap C (genericParameter k) i • Uq.E _ _ _ i ∈ S ∧
      gap C (genericParameter k) i • Uq.F _ _ _ i ∈ S) ∧
    (∀ x, Uq.K _ _ _ x ∈ S) ∧ ∀ i x, T i x ∈ S ↔ x ∈ S} S

/-- **The form of De Concini and Procesi has the same specialisation**, in finite type: its quotient
by `q - ζ` is the algebra, and the classes of `K_λ`, `(q_i - q_i⁻¹) E_i` and `(q_i - q_i⁻¹) F_i` are
`K_λ`, `(ζ_i - ζ_i⁻¹) E_i` and `(ζ_i - ζ_i⁻¹) F_i`. -/
theorem exists_specialization_deConciniProcesi [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    ∃ (T : _) (S : Subalgebra (laurentSubalgebra k k) (Generic k C))
      (π : S →ₐ[k] simplyConnectedSpecialization k C ζ hζ),
      IsLusztigBraid k C hC T ∧ IsDeConciniProcesiForm k C T S ∧ Function.Surjective π ∧
      (∀ x, x ∈ RingHom.ker π ↔ ∃ y : S, x.1 = (RatFunc.X - RatFunc.C (ζ : k)) • y.1) ∧
      (∀ i x, x.1 = gap C (genericParameter k) i • Uq.E _ _ _ i →
        π x = gap C ζ i • simplyConnectedSpecialization.E k C ζ hζ i) ∧
      (∀ i x, x.1 = gap C (genericParameter k) i • Uq.F _ _ _ i →
        π x = gap C ζ i • simplyConnectedSpecialization.F k C ζ hζ i) ∧
      ∀ lam x, x.1 = Uq.K _ _ _ lam → π x = simplyConnectedSpecialization.K k C ζ hζ lam := by
  have hq := genericParameter_not_root (k := k)
  have hT : ∀ i, braidAut (RatFunc k) (genericParameter k) hC hq i = Uq.braid _ _ hC hq i :=
    fun i => (existsUnique_isBraidAut hC hq i).unique
      (existsUnique_isBraidAut hC hq i).choose_spec.1
      ⟨Uq.braid_K hC hq i, by rw [Uq.braid_E, Uq.braidE, if_pos rfl],
        by rw [Uq.braid_F, Uq.braidF, if_pos rfl],
        fun j hj => by rw [Uq.braid_E, Uq.braidE_eq_sum hq hj],
        fun j hj => by rw [Uq.braid_F, Uq.braidF_eq_sum hq hj]⟩
  have hgap : ∀ i (x : Generic k C), gap C (genericParameter k) i • x =
      FurtherNotions.DeConciniProcesi.gap C k i • x := fun i x => by
    refine congrArg (· • x) ?_
    show _ = ((genericParameter k ^ (C.d i : ℤ) : (RatFunc k)ˣ) : RatFunc k) -
      ((genericParameter k ^ (-(C.d i : ℤ)) : (RatFunc k)ˣ) : RatFunc k)
    rw [zpow_neg, zpow_natCast]
  have hsub : ∀ x : Generic k C, (RatFunc.X - RatFunc.C (ζ : k)) • x =
      FurtherNotions.DeConciniProcesi.parameterSub k ζ • x := fun x => by
    refine congrArg (· • x) (congrArg (· - RatFunc.C (ζ : k)) ?_)
    exact congrArg Units.val (zpow_one (genericParameter k)).symm
  obtain ⟨π, hs, hker, hE, hF, hK⟩ :=
    FurtherNotions.DeConciniProcesi.exists_specialization (ζ := ζ) hC hζ
  have hgen := FurtherNotions.DeConciniProcesi.generators_mem_form (k := k) hC
  refine ⟨FurtherNotions.WeightBraid.braid hC hq, FurtherNotions.DeConciniProcesi.form k hC, π,
    ⟨fun i x => ?_, FurtherNotions.WeightBraid.braid_K hC hq⟩,
    ⟨⟨fun i => by rw [hgap, hgap]; exact hgen.1 i, hgen.2, fun i x => ?_⟩, fun S hS => sInf_le ?_⟩,
    hs, fun x => (hker x).trans (exists_congr fun y => ?_), fun i x hx => ?_, fun i x hx => ?_,
    fun lam x hx => ?_⟩
  · rw [hT]
    exact FurtherNotions.WeightBraid.braid_ofRootLattice hC hq i x
  · exact Algebra.mem_sInf.trans ((forall₂_congr fun S hS => hS.2.2 i x).trans
      Algebra.mem_sInf.symm)
  · exact ⟨fun i => by rw [← hgap, ← hgap]; exact hS.1 i, hS.2⟩
  · rw [hsub]
    exact Subtype.ext_iff
  · exact (congrArg π (Subtype.ext (hx.trans (hgap i _)))).trans (hE i)
  · exact (congrArg π (Subtype.ext (hx.trans (hgap i _)))).trans (hF i)
  · exact (congrArg π (Subtype.ext hx)).trans (hK lam)

/-! ### The relations at `ζ` -/

/-- The elements `E_i`, `F_i` and `K_λ` are the classes of those of the quantum group. -/
theorem generators_eq_mk (i : I) (x : I → ℤ) :
    simplyConnectedSpecialization.E k C ζ hζ i =
        mk k C ζ hζ ⟨Uq.E _ _ C.weightDatum i, E_mem_deConciniKacFormBase k _ i⟩ ∧
      simplyConnectedSpecialization.F k C ζ hζ i =
        mk k C ζ hζ ⟨Uq.F _ _ C.weightDatum i, F_mem_deConciniKacFormBase k _ i⟩ ∧
      simplyConnectedSpecialization.K k C ζ hζ x =
        mk k C ζ hζ ⟨Uq.K _ _ C.weightDatum x, K_mem_deConciniKacFormBase k _ x⟩ :=
  ⟨rfl, rfl, rfl⟩

/-- `K_0 = 1` and `K_λ K_μ = K_(λ + μ)`. -/
theorem K_relations :
    simplyConnectedSpecialization.K k C ζ hζ 0 = 1 ∧
      ∀ x y, simplyConnectedSpecialization.K k C ζ hζ x *
          simplyConnectedSpecialization.K k C ζ hζ y =
        simplyConnectedSpecialization.K k C ζ hζ (x + y) :=
  simplyConnectedSpecialization.K_relations k C ζ hζ

/-- `K_λ E_i = ζ ^ (λ, α_i) E_i K_λ`, where `(λ, α_i) = d_i x_i` for the weight `λ` with
coordinates `x`. -/
theorem K_mul_E (x : I → ℤ) (i : I) :
    simplyConnectedSpecialization.K k C ζ hζ x * simplyConnectedSpecialization.E k C ζ hζ i =
      ((ζ ^ ((C.d i : ℤ) * x i) : kˣ) : k) •
        (simplyConnectedSpecialization.E k C ζ hζ i * simplyConnectedSpecialization.K k C ζ hζ x) :=
  simplyConnectedSpecialization.K_mul_E k C ζ hζ x i

/-- `K_λ F_i = ζ ^ (-(λ, α_i)) F_i K_λ`. -/
theorem K_mul_F (x : I → ℤ) (i : I) :
    simplyConnectedSpecialization.K k C ζ hζ x * simplyConnectedSpecialization.F k C ζ hζ i =
      ((ζ ^ (-((C.d i : ℤ) * x i)) : kˣ) : k) •
        (simplyConnectedSpecialization.F k C ζ hζ i * simplyConnectedSpecialization.K k C ζ hζ x) :=
  simplyConnectedSpecialization.K_mul_F k C ζ hζ x i

/-- `(ζ_i - ζ_i⁻¹) (E_i F_i - F_i E_i) = K_(α_i) - K_(α_i)⁻¹`, where the simple root `α_i` has as
coordinates the `i`-th column of the Cartan matrix. -/
theorem E_mul_F_sub (i : I) :
    simplyConnectedSpecialization.K k C ζ hζ (fun j => C.cartan j i) -
        simplyConnectedSpecialization.K k C ζ hζ (fun j => -C.cartan j i) =
      (((ζ ^ C.d i : kˣ) : k) - (((ζ ^ C.d i)⁻¹ : kˣ) : k)) •
        (simplyConnectedSpecialization.E k C ζ hζ i * simplyConnectedSpecialization.F k C ζ hζ i -
          simplyConnectedSpecialization.F k C ζ hζ i *
            simplyConnectedSpecialization.E k C ζ hζ i) :=
  simplyConnectedSpecialization.E_mul_F_sub k C ζ hζ i

/-- The classes of the `E_i`, `F_i` and `K_λ` generate. -/
theorem adjoin_eq_top :
    Algebra.adjoin k (Set.range (simplyConnectedSpecialization.E k C ζ hζ) ∪
      Set.range (simplyConnectedSpecialization.F k C ζ hζ) ∪
      Set.range (simplyConnectedSpecialization.K k C ζ hζ)) = ⊤ :=
  simplyConnectedSpecialization.adjoin_eq_top k C ζ hζ

/-- In finite type, at a root of unity of odd order `l > 3` prime to the symmetrizers, the algebra
is the simply connected quantum group at `q = ζ`: the generators `E_i`, `F_i`, `K_λ` have no other
relations than those of Drinfeld and Jimbo. -/
theorem exists_algEquiv_simplyConnectedQuantumGroup [Fintype I] [DecidableEq I]
    (hC : C.IsFiniteType) {l : ℕ} (hl : 3 < l) (hodd : Odd l) (hd : ∀ i, l.Coprime (C.d i))
    (hprim : IsPrimitiveRoot (ζ : k) l) :
    ∃ e : C.simplyConnectedQuantumGroup k ζ ≃ₐ[k] simplyConnectedSpecialization k C ζ hζ,
      (∀ i, e (CartanDatum.simplyConnectedQuantumGroup.E C k ζ i) =
        simplyConnectedSpecialization.E k C ζ hζ i) ∧
      (∀ i, e (CartanDatum.simplyConnectedQuantumGroup.F C k ζ i) =
        simplyConnectedSpecialization.F k C ζ hζ i) ∧
      ∀ x, e (CartanDatum.simplyConnectedQuantumGroup.K C k ζ x) =
        simplyConnectedSpecialization.K k C ζ hζ x :=
  ⟨AlgEquiv.ofBijective _
      (simplyConnectedSpecialization.ofPresented_bijective hζ hC hl hodd hd hprim),
    simplyConnectedSpecialization.ofPresented_E hζ _,
    simplyConnectedSpecialization.ofPresented_F hζ _,
    simplyConnectedSpecialization.ofPresented_K hζ _⟩

/-! ### The form of the root lattice -/

/-- When the Cartan matrix has nonzero determinant, as in finite type, the algebra with the torus of
the root lattice is a subalgebra, `K_i` being `K_(α_i)`.  It contains `K_λ` only when `λ` is an
integral combination of the simple roots, and its products with the `K_λ` span. -/
theorem exists_injective_of_rootLattice [Fintype I] [DecidableEq I] (h : C.cartan.det ≠ 0) :
    ∃ φ : deConciniKacSpecialization k C ζ →ₐ[k] simplyConnectedSpecialization k C ζ hζ,
      Function.Injective φ ∧
      (∀ i, φ (deConciniKacSpecialization.E k C ζ i) = simplyConnectedSpecialization.E k C ζ hζ i) ∧
      (∀ i, φ (deConciniKacSpecialization.F k C ζ i) = simplyConnectedSpecialization.F k C ζ hζ i) ∧
      (∀ i, φ (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1)) =
        simplyConnectedSpecialization.K k C ζ hζ fun j => C.cartan j i) ∧
      (∀ x, simplyConnectedSpecialization.K k C ζ hζ x ∈ φ.range ↔ ∃ μ, C.cartan.mulVec μ = x) ∧
      Submodule.span k {y | ∃ x lam,
        y = φ x * simplyConnectedSpecialization.K k C ζ hζ lam} = ⊤ := by
  have hinj := rootSum_weightLattice_injective_of_det_ne_zero C h
  refine ⟨ofAdjoint k C ζ hζ, ofAdjoint_injective hinj, fun i => ofAdjoint_E i,
    fun i => ofAdjoint_F i, fun i => (ofAdjoint_K _).trans
      (congrArg _ ((rootSum_weightLattice_single C i 1).trans (one_smul _ _))), fun x => ⟨?_, ?_⟩,
    simplyConnectedSpecialization.span_ofAdjoint_mul_K k C ζ hζ⟩
  · rintro ⟨y, hy⟩
    by_contra hx
    have hx' : x ∉ (rootSum C.weightDatum).range := fun ⟨μ, hμ⟩ =>
      hx ⟨μ, (rootSum_weightLattice_eq_mulVec C μ).symm.trans hμ⟩
    obtain ⟨φ, -⟩ := simplyConnectedSpecialization.exists_character k C ζ hζ 1 fun _ => one_pow 2
    have := (φ.comp (ofAdjoint k C ζ hζ)).toRingHom.domain_nontrivial
    refine one_ne_zero (α := deConciniKacSpecialization k C ζ) (neg_eq_zero.mp
      (simplyConnectedSpecialization.eq_zero_of_sum_ofAdjoint_mul_K_eq_zero (hord := hζ)
        hinj Finset.univ (fun b : Bool => bif b then x else 0) ?_ (fun b => bif b then -1 else y)
        ?_ true (Finset.mem_univ _)))
    · rintro (_ | _) - (_ | _) - hb
      · rfl
      · exact absurd (neg_mem_iff.mp ((zero_sub x) ▸ hb)) hx'
      · exact absurd ((sub_zero x) ▸ hb) hx'
      · rfl
    · have h0 := simplyConnectedSpecialization.K_relations k C ζ hζ
      rw [Fintype.sum_bool]
      simp only [cond_true, cond_false, map_neg, map_one, neg_mul, one_mul, h0.1, mul_one]
      exact neg_add_eq_zero.mpr hy.symm
  · rintro ⟨μ, rfl⟩
    exact ⟨deConciniKacSpecialization.K k C ζ (Finsupp.equivFunOnFinite.symm μ),
      (ofAdjoint_K _).trans (congrArg _ (rootSum_weightLattice_eq_mulVec C _))⟩

/-- In finite type the `K_λ` are linearly independent: the torus part is the group algebra of the
weight lattice. -/
theorem linearIndependent_K [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) :
    LinearIndependent k (simplyConnectedSpecialization.K k C ζ hζ) := by
  have hinj : Function.Injective (rootSum C.weightDatum) :=
    rootSum_weightLattice_injective_of_det_ne_zero C hC.det_cartan_pos.ne'
  have h : LinearIndependent k (deConciniKacSpecialization.K k C ζ) := by
    obtain ⟨w, hw⟩ := hC.exists_isLongestWord
    have hgood := FurtherNotions.DeConciniProcesi.isGoodValue hC hζ
    have h := (linearIndependent_specMonomial hC hgood hw).comp
      (fun μ : I →₀ ℤ => ((0 : Fin w.length → ℕ), μ, (0 : Fin w.length → ℕ)))
      fun μ ν e => (Prod.ext_iff.mp (Prod.ext_iff.mp e).2).1
    rwa [show (specMonomial hC hgood hw ∘ fun μ : I →₀ ℤ => ((0 : Fin w.length → ℕ), μ,
      (0 : Fin w.length → ℕ))) = deConciniKacSpecialization.K k C ζ from
      funext fun μ => specMonomial_torus hC hgood hw μ] at h
  classical
  let H := (rootSum C.weightDatum).range
  let r : (I → ℤ) → I → ℤ := fun x => (x : (I → ℤ) ⧸ H).out
  have hr : ∀ x, ((r x : I → ℤ) : (I → ℤ) ⧸ H) = x := fun x => QuotientAddGroup.out_eq' _
  have hrμ : ∀ x, ∃ μ, rootSum C.weightDatum μ = x - r x := fun x => by
    obtain ⟨μ, hμ⟩ := QuotientAddGroup.eq.mp (hr x)
    exact ⟨μ, hμ.trans (neg_add_eq_sub _ _)⟩
  choose μ hμ using hrμ
  have hK : ∀ x, simplyConnectedSpecialization.K k C ζ hζ x =
      ofAdjoint k C ζ hζ (deConciniKacSpecialization.K k C ζ (μ x)) *
        simplyConnectedSpecialization.K k C ζ hζ (r x) := fun x => by
    rw [ofAdjoint_K, (K_relations k C ζ hζ).2, hμ, sub_add_cancel]
  rw [linearIndependent_iff']
  intro s c hs
  have h1 : ∑ y ∈ s.image r, ofAdjoint k C ζ hζ
      (∑ x ∈ s with r x = y, c x • deConciniKacSpecialization.K k C ζ (μ x)) *
        simplyConnectedSpecialization.K k C ζ hζ y = 0 := by
    refine (Finset.sum_congr rfl fun y _ => ?_).trans ((Finset.sum_fiberwise_of_maps_to
      (fun x hx => Finset.mem_image_of_mem r hx)
      fun x => c x • simplyConnectedSpecialization.K k C ζ hζ x).trans hs)
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hK x, (Finset.mem_filter.mp hx).2, map_smul, smul_mul_assoc]
  have h2 := simplyConnectedSpecialization.eq_zero_of_sum_ofAdjoint_mul_K_eq_zero (hord := hζ) hinj
    (s.image r) id (by
      intro i hi j hj hij
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨y, -, rfl⟩ := Finset.mem_image.mp hj
      have e : (x : (I → ℤ) ⧸ H) = y := by
        rw [← hr x, ← hr y]
        exact (QuotientAddGroup.eq_iff_sub_mem).mpr hij
      exact congrArg Quotient.out e) _ h1
  intro x hx
  have hli : LinearIndepOn k (fun x => deConciniKacSpecialization.K k C ζ (μ x)) {y | r y = r x} :=
    h.comp (fun y : {y | r y = r x} => μ y) fun y z e => Subtype.ext (by
      have h3 := congrArg (rootSum C.weightDatum) e
      rw [hμ, hμ, y.2, z.2] at h3
      exact sub_left_injective h3)
  exact linearIndepOn_iff'.mp hli (s.filter fun y => r y = r x) c
    (fun y hy => (Finset.mem_filter.mp hy).2) (h2 (r x) (Finset.mem_image_of_mem r hx)) x
    (Finset.mem_filter.mpr ⟨hx, rfl⟩)

/-- In finite type `E_i` and `F_i` do not commute. -/
theorem E_mul_F_ne [Fintype I] [DecidableEq I] (hC : C.IsFiniteType) (i : I) :
    simplyConnectedSpecialization.E k C ζ hζ i * simplyConnectedSpecialization.F k C ζ hζ i ≠
      simplyConnectedSpecialization.F k C ζ hζ i * simplyConnectedSpecialization.E k C ζ hζ i := by
  intro h
  have h1 := E_mul_F_sub k C ζ hζ i
  rw [h, sub_self, smul_zero, sub_eq_zero] at h1
  have h2 := congrFun ((linearIndependent_K k C ζ hζ hC).injective h1) i
  rw [C.cartan_diag] at h2
  omega

/-! ### Representations -/

/-- In type `A₁` the algebra has at every `ζ` a representation on a three-dimensional space with
basis `u`, `F u`, `F² u`.  So `F² ≠ 0` also when `ζ² = -1`, where `[2]` vanishes. -/
theorem exists_rep_typeA_one
    (hζ : ∀ i n, 0 < n → n ≤ (CartanDatum.typeA 1).d i → ζ ^ (2 * n) ≠ 1) :
    ∃ φ : simplyConnectedSpecialization k (CartanDatum.typeA 1) ζ hζ →ₐ[k]
        Matrix (Fin 3) (Fin 3) k,
      φ (simplyConnectedSpecialization.E k _ ζ hζ 0) =
        ((ζ : k) + ((ζ⁻¹ : kˣ) : k)) • !![0, 1, 0; 0, 0, 1; 0, 0, 0] ∧
      φ (simplyConnectedSpecialization.F k _ ζ hζ 0) = !![0, 0, 0; 1, 0, 0; 0, 1, 0] ∧
      ∀ x : Fin 1 → ℤ, φ (simplyConnectedSpecialization.K k _ ζ hζ x) =
        Matrix.diagonal ![((ζ ^ x 0 : kˣ) : k), 1, ((ζ ^ (-x 0) : kˣ) : k)] := by
  obtain ⟨ψ, hψ, hE, hF, hK⟩ := exists_typeA_one_weightDatum_rep k ζ
  obtain ⟨φ, hφ, -⟩ := simplyConnectedSpecialization.existsUnique_lift k _ ζ hζ ψ hψ
  exact ⟨φ, (DFunLike.congr_fun hφ _).trans hE, (DFunLike.congr_fun hφ _).trans hF,
    fun x => (DFunLike.congr_fun hφ _).trans (hK x)⟩

/-- Every character of the weight lattice with the values `1` and `-1` at the simple roots extends
to a character of the algebra that kills the `E_i` and the `F_i`. -/
theorem exists_character (χ : Multiplicative (I → ℤ) →* kˣ)
    (hχ : ∀ i, χ (.ofAdd fun j => C.cartan j i) ^ 2 = 1) :
    ∃ φ : simplyConnectedSpecialization k C ζ hζ →ₐ[k] k,
      (∀ i, φ (simplyConnectedSpecialization.E k C ζ hζ i) = 0) ∧
      (∀ i, φ (simplyConnectedSpecialization.F k C ζ hζ i) = 0) ∧
      ∀ x, φ (simplyConnectedSpecialization.K k C ζ hζ x) = χ (.ofAdd x) :=
  simplyConnectedSpecialization.exists_character k C ζ hζ χ hχ

/-- In type `A₁` over the complex numbers there are four characters. -/
theorem card_character_typeA_one {ζ : ℂˣ}
    (hζ : ∀ i n, 0 < n → n ≤ (CartanDatum.typeA 1).d i → ζ ^ (2 * n) ≠ 1) :
    Nat.card (simplyConnectedSpecialization ℂ (CartanDatum.typeA 1) ζ hζ →ₐ[ℂ] ℂ) = 4 :=
  simplyConnectedSpecialization.card_character_typeA_one hζ

end QuantumGroup.SimplyConnectedSpecializationSanity

end
