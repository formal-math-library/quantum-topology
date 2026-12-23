import Canon.Lemmas.QuantumAffine.HernandezLeclerc.GrothendieckRing
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SimpleIndependent
import Canon.Lemmas.QuantumAffine.HernandezLeclerc.SlTwoCategorification
import Canon.Lemmas.QuantumAffine.LoopExistence.TensorExists
import Canon.Lemmas.QuantumGroup.QuantumAffine.EvalTensorOrder
import Canon.Lemmas.QuantumGroup.QuantumAffine.ExampleCategories
import Canon.Lemmas.QuantumGroup.QuantumAffine.TrivialTensor
import Canon.QuantumGroup.HernandezLeclerc.MonoidalCategorification
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Tactic

/-!
# Tests of monoidal categorifications

`C_1` of quantum affine `sl(2)` at `q = 2` categorifies the cluster algebra with one exchangeable
and one frozen variable, its three cluster variables being the two fundamental modules and a
Kirillov–Reshetikhin module; cluster monomials of a categorified algebra are linearly independent.
The category of trivial modules categorifies the cluster algebra of the empty seed, which is `ℤ`,
and no larger ring.  Seeds with one frozen variable and
no exchangeable one, modules at `q = i` and the decomposable datum `A₁ × A₁` tell the clauses
apart.
-/

namespace QuantumGroup

namespace MonoidalCategorificationSanity

open QuantumGroup.QuantumAffine QuantumAffineExampleModules Cluster SkewSymmetrizableSeed
open CartanDatum (typeA)

section Trivial

/-- The class of the trivial module of quantum affine `sl(2)` at `q = 2`. -/
noncomputable abbrev trivialClass : RepGroup (typeA 1) two :=
  RepGroup.of _ two (unitModule (typeA 1) two)

/-- With no exchangeable label only the seed itself is reachable. -/
theorem reachable_iff {F : Type*} [Field F] {m : ℕ}
    (S T : (Fin m → F) × Matrix (Fin m) (∅ : Finset (Fin m)) ℤ) :
    LabelledReachable S T ↔ T = S := by
  refine ⟨fun h => ?_, fun h => h ▸ .refl⟩
  induction h with
  | refl => rfl
  | tail _ h _ =>
    obtain ⟨⟨k, hk⟩, -⟩ := h
    exact absurd hk (Finset.notMem_empty k)

/-- A ring of rational numbers that are all integers is identified with the Grothendieck group of
the trivial modules. -/
theorem exists_isClassRingIso (A : Subring ℚ) (hA : A ≤ (Int.castRingHom ℚ).range) :
    ∃ Φ : A →+ RepGroup (typeA 1) two,
      IsClassRingIso (typeA 1) two (IsTrivialModule (typeA 1) two) Φ ∧
      ∀ a : A, Φ a = (a : ℚ).num • trivialClass := by
  obtain ⟨Φ, hinj, hrange, hone, hΦ, hmul⟩ := TrivialTensor.exists_ringIso A hA
  exact ⟨Φ, ⟨hinj, hrange,
    ⟨_, isTrivialModule_unitModule _ _, isTrivialModule_unitModule _ _, hone⟩,
    fun V W hV hW => ⟨_, TrivialTensor.isTensorProduct hV hW (isTrivialModule_unitModule _ _),
      isTrivialModule_unitModule _ _⟩, hmul⟩, hΦ⟩

/-- A seed with integral cluster and no exchangeable label generates integers only. -/
theorem clusterSubring_le {m : ℕ} (x : Fin m → ℤ) :
    clusterSubring ((fun i => (x i : ℚ)), (0 : Matrix (Fin m) (∅ : Finset (Fin m)) ℤ)) ≤
      (Int.castRingHom ℚ).range := by
  refine Subring.closure_le.2 ?_
  rintro _ ⟨T, hT, i, rfl⟩
  rw [(reachable_iff _ _).1 hT]
  exact ⟨x i, rfl⟩

/-- **Example.** The category of trivial modules is a monoidal categorification of the cluster
algebra of the empty seed: its one cluster monomial is `1`, and it has no cluster variable. -/
theorem exists_isMonoidalCategorification_empty :
    ∃ Φ : clusterSubring ((fun i => i.elim0 : Fin 0 → ℚ),
        (0 : Matrix (Fin 0) (∅ : Finset (Fin 0)) ℤ)) →+ RepGroup (typeA 1) two,
      IsMonoidalCategorification (typeA 1) two (IsTrivialModule (typeA 1) two) ((fun
        i => i.elim0 : Fin 0 → ℚ),
        (0 : Matrix (Fin 0) (∅ : Finset (Fin 0)) ℤ)) Φ := by
  obtain ⟨Φ, hiso, hΦ⟩ := exists_isClassRingIso (clusterSubring
      ((fun i => i.elim0 : Fin 0 → ℚ), (0 : Matrix (Fin 0) (∅ : Finset (Fin 0)) ℤ))) <| by
    refine Subring.closure_le.2 fun z hz => ?_
    change ∃ T, _ ∧ ∃ i : Fin 0, _ at hz
    obtain ⟨T, -, i, -⟩ := hz
    exact i.elim0
  refine ⟨Φ, hiso, ?_, ?_⟩
  · ext z
    constructor
    · rintro ⟨a, ⟨T, -, e, he⟩, rfl⟩
      refine ⟨_, ⟨isTrivialModule_unitModule _ _, TrivialTensor.isRealSimple two⟩, ?_⟩
      rw [Finset.univ_eq_empty, Finset.prod_empty] at he
      rw [hΦ, ← he, Rat.num_one, one_zsmul]
    · rintro ⟨V, ⟨hV, -⟩, rfl⟩
      refine ⟨1, ⟨_, .refl, Fin.elim0, by simp⟩, ?_⟩
      rw [hΦ, TrivialTensor.of_eq TrivialTensor.not_isOfFinOrder_two hV
        (isTrivialModule_unitModule _ _)]
      simp
  · ext z
    constructor
    · rintro ⟨a, ⟨T, -, i, -⟩, -⟩
      exact i.elim0
    · rintro ⟨V, ⟨hV, -, hp⟩, -⟩
      exact absurd hV hp.2.2.2.1

/-- **Non-example.** A frozen variable of value `2` gives a ring isomorphism onto the
Grothendieck group of the trivial modules, but no categorification: `2` is no class of a simple
module. -/
theorem isClassRingIso_not_isMonoidalCategorification_two :
    (∃ Φ : clusterSubring ((fun _ => 2 : Fin 1 → ℚ),
        (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ)) →+ RepGroup (typeA 1) two,
      IsClassRingIso (typeA 1) two (IsTrivialModule (typeA 1) two) Φ) ∧
    ∀ Φ, ¬ IsMonoidalCategorification (typeA 1) two (IsTrivialModule (typeA 1) two) ((fun _ =>
        2 : Fin 1 → ℚ),
        (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ)) Φ := by
  constructor
  · obtain ⟨Φ, hΦ, -⟩ :=
      exists_isClassRingIso _ (clusterSubring_le fun _ : Fin 1 => (2 : ℤ))
    exact ⟨Φ, hΦ⟩
  · rintro Φ ⟨⟨-, -, ⟨U, hU, -, hΦ1⟩, -, -⟩, hmon, -⟩
    have h2 : (2 : ℚ) ∈ clusterMonomials ((fun _ => 2 : Fin 1 → ℚ),
        (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ)) := ⟨_, .refl, fun _ => 1, by simp⟩
    obtain ⟨V, ⟨hV, -⟩, hVe⟩ := hmon.subset ⟨(2 : clusterSubring _), h2, rfl⟩
    rw [show (2 : clusterSubring ((fun _ => 2 : Fin 1 → ℚ),
        (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ))) = 1 + 1 by norm_num, map_add, hΦ1] at hVe
    obtain ⟨ψ, hψ⟩ := TrivialTensor.exists_rank (typeA 1) two
    have := congrArg ψ hVe
    rw [map_add, hψ, hψ, hU.1, hV.1] at this
    omega

/-- **Non-example.** A frozen variable of value `1` would be a real prime simple object of class
`1`, and a trivial module is not prime. -/
theorem not_isMonoidalCategorification_one :
    ∀ Φ, ¬ IsMonoidalCategorification (typeA 1) two (IsTrivialModule (typeA 1) two) ((fun _ =>
        1 : Fin 1 → ℚ),
        (0 : Matrix (Fin 1) (∅ : Finset (Fin 1)) ℤ)) Φ := by
  rintro Φ ⟨-, -, hvar⟩
  obtain ⟨V, ⟨hV, -, hp⟩, -⟩ := hvar.subset ⟨1, ⟨_, .refl, 0, rfl⟩, rfl⟩
  exact hp.2.2.2.1 hV

/-- A ring identified with the Grothendieck group of the trivial modules consists of integers:
the polynomial ring is not one. -/
theorem mem_intCast_range_of_isClassRingIso :
    ∀ (A : Subring (FractionRing (Polynomial ℤ))) (Φ : A →+ RepGroup (typeA 1) two),
      IsClassRingIso (typeA 1) two (IsTrivialModule (typeA 1) two) Φ →
        ∀ a : A, ∃ n : ℤ, a = n := by
  rintro A Φ ⟨hinj, hrange, ⟨U, hU, -, hΦ1⟩, -, -⟩ a
  have ha : Φ a ∈ classGroup (typeA 1) two (IsTrivialModule (typeA 1) two) :=
    hrange ▸ ⟨a, rfl⟩
  rw [TrivialTensor.classGroup_eq, AddSubgroup.mem_zmultiples_iff] at ha
  obtain ⟨n, hn⟩ := ha
  refine ⟨n, hinj ?_⟩
  rw [← zsmul_one n, map_zsmul, hΦ1, ← hn,
    TrivialTensor.of_eq TrivialTensor.not_isOfFinOrder_two hU (isTrivialModule_unitModule _ _)]

/-- **Non-example.** The zero map is no class ring isomorphism, and no category without the
trivial module has one. -/
theorem not_isClassRingIso_zero (A : Subring ℚ) :
    ¬ IsClassRingIso (typeA 1) two (IsTrivialModule (typeA 1) two) (0 : A →+ _) ∧
      ∀ Φ : A →+ RepGroup (typeA 1) two,
        ¬ IsClassRingIso (typeA 1) two (fun V => Module.finrank ℂ V = 2) Φ := by
  constructor
  · rintro ⟨-, -, ⟨U, hU, -, hΦ1⟩, -, -⟩
    obtain ⟨ψ, hψ⟩ := TrivialTensor.exists_rank (typeA 1) two
    have := congrArg ψ hΦ1
    rw [AddMonoidHom.zero_apply, map_zero, hψ, hU.1] at this
    simp at this
  · rintro Φ ⟨-, -, ⟨U, hU, (h2 : Module.finrank ℂ U = 2), -⟩, -, -⟩
    have := hU.1
    omega

end Trivial

section Clauses

/-- Example: with a zero object the category categorifies the same cluster algebra: a zero
module is no real simple object. -/
theorem isMonoidalCategorification_zero_object (q : ℂˣ) (hq : q ^ 2 ≠ 1) :
    IsMonoidalCategorification (CartanDatum.typeA 1) q
      (fun V => V = unitModule _ q ∨ Subsingleton V) emptySeed
      (multiplesMap exists_int_of_mem_emptySeed (RepGroup.of _ q (unitModule _ q))) := by
  refine ⟨⟨multiplesMap_injective _ (isTrivialModule_unitModule _ q).1,
    (multiplesMap_range _ _).trans (classGroup_or_zero q).symm,
    ⟨_, isTrivialModule_unitModule _ q, .inl rfl, multiplesMap_one _ _⟩, ?_,
    fun a b V W T hV hW hT ha hb => multiplesMap_mul_or_zero _ hq hV hW hT a b ha hb⟩,
    Set.ext fun z => ⟨?_, ?_⟩, Set.ext fun z => ⟨?_, ?_⟩⟩
  · intro V W hV hW
    rcases hV with rfl | hV
    · rcases hW with rfl | hW
      · exact ⟨_, TrivialTensor.isTensorProduct (isTrivialModule_unitModule _ q)
          (isTrivialModule_unitModule _ q) (isTrivialModule_unitModule _ q), .inl rfl⟩
      · exact ⟨W, isTensorProduct_of_subsingleton _ _ _ (.inr hW), .inr hW⟩
    · exact ⟨V, isTensorProduct_of_subsingleton _ _ _ (.inl hV), .inr hV⟩
  · rintro ⟨a, ha, rfl⟩
    have ha1 : a = 1 := Subtype.ext ((mem_clusterMonomials_emptySeed_iff _).1 ha)
    subst ha1
    exact ⟨_, ⟨.inl rfl, TrivialTensor.isRealSimple q⟩, (multiplesMap_one _ _).symm⟩
  · rintro ⟨V, ⟨rfl | hV, hs, -⟩, rfl⟩
    · exact ⟨1, (mem_clusterMonomials_emptySeed_iff _).2 rfl, multiplesMap_one _ _⟩
    · exact absurd (IsSimpleModule.nontrivial (QuantumAffine (CartanDatum.typeA 1) q) V)
        (not_nontrivial_iff_subsingleton.2 hV)
  · rintro ⟨a, ⟨T, -, i, -⟩, rfl⟩
    exact i.elim0
  · rintro ⟨V, ⟨rfl | hV, hs, hp⟩, rfl⟩
    · exact absurd (isTrivialModule_unitModule _ q) hp.2.2.2.1
    · have := hp.2.2.1
      exact absurd (IsSimpleModule.nontrivial (QuantumAffine (CartanDatum.typeA 1) q) V)
        (not_nontrivial_iff_subsingleton.2 hV)

/-- Non-example: at `q = i` the multiples of the trivial class are not onto the group of the
category with the objects `1` and `χ`. -/
theorem not_isClassRingIso_not_onto :
    ¬ IsClassRingIso (CartanDatum.typeA 1) unitI
      (fun V => V = unitModule _ unitI ∨ V = signChi)
      (multiplesMap exists_int_of_mem_emptySeed
        (RepGroup.of _ unitI (unitModule _ unitI))) := by
  rintro ⟨-, hr, -⟩
  have hmem : RepGroup.of _ unitI signChi ∈ classGroup _ unitI
      (fun V => V = unitModule (CartanDatum.typeA 1) unitI ∨ V = signChi) :=
    AddSubgroup.subset_closure (Set.mem_image_of_mem _ (show signChi ∈
      {V | V = unitModule (CartanDatum.typeA 1) unitI ∨ V = signChi} from .inr rfl))
  rw [← hr] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact smul_ne_signChi _ ha

/-- Non-example: at `q = i` the map `a + b i ↦ a [1] + b [χ]` goes beyond the group of the
trivial category. -/
theorem not_isClassRingIso_too_large :
    ¬ IsClassRingIso (CartanDatum.typeA 1) unitI (fun V => V = unitModule _ unitI)
      (gaussianMap (RepGroup.of _ unitI (unitModule _ unitI)) (RepGroup.of _ unitI signChi)) := by
  rintro ⟨-, hr, -⟩
  have hmem : RepGroup.of _ unitI signChi ∈
      (gaussianMap (RepGroup.of _ unitI (unitModule (CartanDatum.typeA 1) unitI))
        (RepGroup.of _ unitI signChi)).range := ⟨gaussianI, (gaussianMap_values _ _).2.1⟩
  rw [hr, ← multiplesMap_range exists_int_of_mem_emptySeed] at hmem
  obtain ⟨a, ha⟩ := hmem
  exact smul_ne_signChi _ ha

/-- Non-example: `a + b i ↦ a [1] + b [χ]` is an additive bijection onto the group of the
category with the objects `1` and `χ`, and not multiplicative, `χ ⊗ χ` being `1` and `i i` being
`-1`. -/
theorem not_isClassRingIso_gaussian :
    ¬ IsClassRingIso (CartanDatum.typeA 1) unitI
      (fun V => V = unitModule _ unitI ∨ V = signChi)
      (gaussianMap (RepGroup.of _ unitI (unitModule _ unitI)) (RepGroup.of _ unitI signChi)) := by
  rintro ⟨-, -, -, -, hm⟩
  have h := hm gaussianI gaussianI signChi signChi (unitModule _ unitI) (.inr rfl) (.inr rfl)
    (isTensorProduct_signModule _ _ _ _ _ _ _ _ _ (fun _ => by simp))
    (gaussianMap_values _ _).2.1 (gaussianMap_values _ _).2.1
  rw [(gaussianMap_values _ _).2.2] at h
  have h2 : (2 : ℤ) • RepGroup.of (CartanDatum.typeA 1) unitI (unitModule _ unitI) = 0 := by
    rw [two_zsmul]
    nth_rw 1 [← h]
    exact neg_add_cancel _
  exact absurd (eq_zero_of_smul_eq_zero (isTrivialModule_unitModule _ unitI).1 h2) (by norm_num)

/-- Non-example: without tensor products there is no monoidal category: for `A₁ × A₁`, which has
no highest root, the category of the trivial module is none. -/
theorem not_isClassRingIso_A1A1 (q : ℂˣ) :
    ¬ IsClassRingIso typeA1A1 q (fun V => V = unitModule _ q)
      (multiplesMap exists_int_of_mem_emptySeed (RepGroup.of _ q (unitModule _ q))) := by
  rintro ⟨-, -, -, ht, -⟩
  obtain ⟨T, hT, -⟩ := ht _ _ rfl rfl
  exact not_isTensorProduct_A1A1 q _ _ T hT

/-- Non-example: with `1 ⊕ 1` beside `1` the classes are still the multiples of the trivial one,
and the category is not monoidal, the square of `1 ⊕ 1` having dimension four. -/
theorem not_isClassRingIso_not_closed :
    ¬ IsClassRingIso (CartanDatum.typeA 1) two
      (fun V => V = unitModule _ two ∨ V = prodModule (unitModule _ two) (unitModule _ two))
      (multiplesMap exists_int_of_mem_emptySeed (RepGroup.of _ two (unitModule _ two))) := by
  rintro ⟨-, -, -, ht, -⟩
  obtain ⟨T, hT, hp⟩ := ht _ _ (.inr rfl) (.inr rfl)
  have h := finrank_of_isTensorProduct hT
  have h1 := (isTrivialModule_unitModule (CartanDatum.typeA 1) two).1
  have h2 : Module.finrank ℂ
      (prodModule (unitModule (CartanDatum.typeA 1) two) (unitModule _ two)) = 2 := by
    rw [finrank_prodModule, h1]
  rw [h2] at h
  rcases hp with rfl | rfl <;> omega

end Clauses

section CategoryOne

/-- **Example.** For quantum affine `sl(2)` at `q = 2` the category `C_1` has as Grothendieck
ring the cluster algebra of one exchangeable and one frozen variable, and its product is not
trivial: the class of `V_{q²} ⊗ V_1` is that of the Kirillov–Reshetikhin module plus `1`. -/
theorem exists_isClassRingIso_categoryC_one :
    ∃ Φ : clusterSubring ((fun u => algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) _
          (MvPolynomial.X u) : Fin (1 + 1) → FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)),
          -hernandezLeclercMatrix CartanDatum.slTwo.cartan (Finset.univ : Finset (Fin 1))) →+
            RepGroup CartanDatum.slTwo EvalTensor.two,
      IsClassRingIso CartanDatum.slTwo EvalTensor.two
          (IsInCategoryC CartanDatum.slTwo EvalTensor.two (bipartiteHeight (Finset.univ : Finset (Fin 1))) 1)
          Φ ∧
        ∃ V V' W : TypeOneModule CartanDatum.slTwo EvalTensor.two,
          IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two V 0 1 (EvalTensor.two ^ (2 : ℤ)) ∧
          IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two V' 0 1 1 ∧
          IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two W 0 2 1 ∧
          ∃ a b : clusterSubring ((fun u => algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) _
              (MvPolynomial.X u) : Fin (1 + 1) → FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)),
              -hernandezLeclercMatrix CartanDatum.slTwo.cartan (Finset.univ : Finset (Fin 1))),
            Φ a = RepGroup.of _ EvalTensor.two V ∧ Φ b = RepGroup.of _ EvalTensor.two V' ∧
            Φ (a * b) = RepGroup.of _ EvalTensor.two W + Φ 1 := by
  have hq : ¬ IsOfFinOrder EvalTensor.two := fun h => EvalTensor.qPow_two_not_isOfFinOrder 0 (by rwa [EvalTensor.qPow_two])
  obtain ⟨-, -, Φ, hΦ, hval⟩ := exists_classRingIso_neighbours_of_exists_isTensorProduct
    (n := 1) (C := CartanDatum.slTwo) (q := EvalTensor.two) (I₀ := Finset.univ)
    EvalTensor.slTwo_isFiniteType EvalTensor.slTwo_isIndecomposable (fun _ => rfl)
    (fun i j h => absurd h (by rw [Subsingleton.elim j i, CartanDatum.slTwo.cartan_diag]; norm_num))
    hq (fun V W => exists_isTensorProduct EvalTensor.slTwo_isFiniteType
      EvalTensor.slTwo_isIndecomposable hq V W)
  obtain ⟨⟨V, hV, a, ha, hΦa⟩, ⟨W, hW, c, hc, hΦc⟩, ⟨V', hV', b, hb, hΦb⟩⟩ := hval 0
  refine ⟨Φ, hΦ, V, V', W, by simpa [bipartiteHeight] using hV,
    by simpa [bipartiteHeight] using hV', by simpa [bipartiteHeight] using hW, a, b, hΦa, hΦb, ?_⟩
  rw [← hΦc, ← map_add]
  refine congrArg Φ (Subtype.ext ?_)
  rw [Subring.coe_mul, Subring.coe_add, Subring.coe_one, ha, hb, hc]
  have hn : neighbourVertices CartanDatum.slTwo.cartan (0 : Fin 1) = ∅ :=
    Finset.filter_eq_empty_iff.2 fun j _ => by
      rw [Subsingleton.elim j 0, CartanDatum.slTwo.cartan_diag]
      norm_num
  rw [neighbourVariable, hn, Finset.prod_empty]
  simp only [indeterminates]
  field_simp

/-- **Example.** `C_1` of quantum affine `sl(2)` at `q = 2` is a monoidal categorification: the
two fundamental modules `V`, `V'` and the Kirillov–Reshetikhin module `W` are, up to isomorphism,
real prime simple objects, they are the three cluster variables, and for every `k` the class `[V] ^ k` is that of a
simple module, so the tensor powers of `V` stay simple. -/
theorem exists_isMonoidalCategorification_categoryC_one :
    ∃ Φ : clusterSubring ((fun u => algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) _
          (MvPolynomial.X u) : Fin (1 + 1) → FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)),
          -hernandezLeclercMatrix CartanDatum.slTwo.cartan (Finset.univ : Finset (Fin 1))) →+
        RepGroup CartanDatum.slTwo EvalTensor.two,
      IsMonoidalCategorification CartanDatum.slTwo EvalTensor.two (IsInCategoryC CartanDatum.slTwo EvalTensor.two
        (bipartiteHeight (Finset.univ : Finset (Fin 1))) 1)
        ((fun u => algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) _
          (MvPolynomial.X u) : Fin (1 + 1) → FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)),
          -hernandezLeclercMatrix CartanDatum.slTwo.cartan (Finset.univ : Finset (Fin 1))) Φ ∧
      ∃ V W V' : TypeOneModule CartanDatum.slTwo EvalTensor.two,
        IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two V 0 1 (EvalTensor.two ^ (2 : ℤ)) ∧
        IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two W 0 2 1 ∧
        IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two V' 0 1 1 ∧
        (∀ U ∈ [V, W, V'], (∃ U' : TypeOneModule CartanDatum.slTwo EvalTensor.two,
            Nonempty (U ≃ₗ[QuantumAffine CartanDatum.slTwo EvalTensor.two] U') ∧
              IsRealSimple CartanDatum.slTwo EvalTensor.two U' ∧
              IsPrimeSimple CartanDatum.slTwo EvalTensor.two (IsInCategoryC CartanDatum.slTwo EvalTensor.two
        (bipartiteHeight (Finset.univ : Finset (Fin 1))) 1) U') ∧
          ∃ a : clusterSubring ((fun u => algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) _
          (MvPolynomial.X u) : Fin (1 + 1) → FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)),
          -hernandezLeclercMatrix CartanDatum.slTwo.cartan (Finset.univ : Finset (Fin 1))),
            (a : FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)) ∈ clusterVariables ((fun u => algebraMap (MvPolynomial (Fin (1 + 1)) ℚ) _
          (MvPolynomial.X u) : Fin (1 + 1) → FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)),
          -hernandezLeclercMatrix CartanDatum.slTwo.cartan (Finset.univ : Finset (Fin 1))) ∧
              Φ a = RepGroup.of _ EvalTensor.two U) ∧
        ∀ a, Φ a = RepGroup.of _ EvalTensor.two V → ∀ k : ℕ,
          ∃ U : TypeOneModule CartanDatum.slTwo EvalTensor.two,
            IsSimpleModule (QuantumAffine CartanDatum.slTwo EvalTensor.two) U ∧
              Φ (a ^ k) = RepGroup.of _ EvalTensor.two U := by
  have hq : ¬ IsOfFinOrder EvalTensor.two := fun h =>
    EvalTensor.qPow_two_not_isOfFinOrder 0 (by rwa [EvalTensor.qPow_two])
  obtain ⟨Φ, h, V, W, V', hV, hW, hV', a, b, c, ha, hb, hc, hΦa, hΦb, hΦc⟩ :=
    exists_isMonoidalCategorification_slTwo hq
  have hnew : (slTwoExchanged : FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)) ∈
      clusterVariables slTwoSeed :=
    ⟨_, Relation.ReflTransGen.single ⟨slTwoLabel, rfl⟩, Fin.castAdd 1 0, by
      rw [mutationAt_slTwoSeed, Function.update_self]⟩
  obtain ⟨⟨hinj, -, -, -, -⟩, hmon, hvar⟩ := id h
  have key : ∀ (z : clusterSubring slTwoSeed) (U : TypeOneModule CartanDatum.slTwo EvalTensor.two)
      (u : ℂˣ) (k : ℕ), IsKirillovReshetikhin CartanDatum.slTwo EvalTensor.two U 0 k u →
      (z : FractionRing (MvPolynomial (Fin (1 + 1)) ℚ)) ∈ clusterVariables slTwoSeed →
      Φ z = RepGroup.of _ EvalTensor.two U →
      ∃ U' : TypeOneModule CartanDatum.slTwo EvalTensor.two,
        Nonempty (U ≃ₗ[QuantumAffine CartanDatum.slTwo EvalTensor.two] U') ∧
        IsRealSimple CartanDatum.slTwo EvalTensor.two U' ∧
        IsPrimeSimple CartanDatum.slTwo EvalTensor.two (IsInCategoryC CartanDatum.slTwo EvalTensor.two
        (bipartiteHeight (Finset.univ : Finset (Fin 1))) 1) U' := by
    intro z U u k hU hz hΦz
    obtain ⟨U', ⟨-, hr, hp⟩, he⟩ := hvar.subset ⟨z, hz, rfl⟩
    obtain ⟨φ, hφ, -⟩ := exists_injective_addMonoidHom_qCharacter CartanDatum.slTwo EvalTensor.two
      EvalTensor.slTwo_isFiniteType hq
    have := hr.1
    obtain ⟨e⟩ := nonempty_equiv_of_qCharacter_eq EvalTensor.slTwo_isFiniteType hq U U'
      (by rw [← hφ, ← hφ, ← hΦz, he])
    exact ⟨U', ⟨e⟩, hr, hp⟩
  refine ⟨Φ, h, V, W, V', hV, hW, hV', ?_, fun a' ha' k => ?_⟩
  · have h1 : ∀ u, (indeterminates (n := 1) u) ∈ clusterVariables slTwoSeed :=
      fun u => ⟨_, .refl, u, rfl⟩
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl | rfl
    · exact ⟨key a _ _ _ hV (ha ▸ h1 _) hΦa,
        a, ha ▸ h1 _, hΦa⟩
    · exact ⟨key b _ _ _ hW (hb ▸ h1 _) hΦb,
        b, hb ▸ h1 _, hΦb⟩
    · exact ⟨key c _ _ _ hV' (hc ▸ hnew) hΦc,
        c, hc ▸ hnew, hΦc⟩
  · obtain rfl : a' = a := hinj (ha'.trans hΦa.symm)
    obtain ⟨U, ⟨-, hU⟩, he⟩ := hmon.subset ⟨a' ^ k,
      ⟨slTwoSeed, .refl, Fin.addCases (fun _ => k) (fun _ => 0), by
        simp only [Fin.prod_univ_add, Fin.prod_univ_one, Fin.addCases_left, Fin.addCases_right,
          pow_zero, mul_one, SubmonoidClass.coe_pow, ha]
        rfl⟩, rfl⟩
    exact ⟨U, hU.1, he.symm⟩

end CategoryOne

section Properties

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}
variable {F : Type*} [Field F] {m : ℕ} {ex : Finset (Fin m)}
variable {p : TypeOneModule C q → Prop} {S : (Fin m → F) × Matrix (Fin m) ex ℤ}
variable {Φ : clusterSubring S →+ RepGroup C q}

/-- `1` is never a cluster variable of a categorified cluster algebra, as the trivial module is
the only module of dimension one and is not prime. -/
theorem one_notMem_clusterVariables (hq : ∀ i, ∀ n : ℕ, n ≠ 0 → qPow C q i ^ n ≠ 1)
    (h : IsMonoidalCategorification C q p S Φ) : (1 : F) ∉ clusterVariables S := by
  intro h1
  obtain ⟨⟨-, -, ⟨U, hU, -, hΦ1⟩, -, -⟩, -, hvar⟩ := h
  obtain ⟨V, ⟨-, -, hV⟩, hVe⟩ := hvar.subset ⟨1, h1, rfl⟩
  obtain ⟨ψ, hψ⟩ := TrivialTensor.exists_rank C q
  have h2 := congrArg ψ (hVe.trans hΦ1)
  rw [hψ, hψ, hU.1] at h2
  exact hV.2.2.2.1 (isTrivialModule_of_finrank_one C q hq V (by omega))

/-- In a categorification the square of a real simple object has again the class of a real simple
object, as the square of a cluster monomial is one. -/
theorem exists_realSimple_square (h : IsMonoidalCategorification C q p S Φ)
    {V : TypeOneModule C q} (hV : p V) (hr : IsRealSimple C q V) :
    ∃ T W, IsTensorProduct C q V V T ∧ p W ∧ IsRealSimple C q W ∧
      RepGroup.of C q T = RepGroup.of C q W := by
  obtain ⟨⟨-, -, -, hclosed, hmul⟩, hmon, -⟩ := h
  obtain ⟨a, ⟨U, hU, e, he⟩, ha⟩ := hmon.superset ⟨V, ⟨hV, hr⟩, rfl⟩
  obtain ⟨T, hT, -⟩ := hclosed V V hV hV
  have hsq : ((a * a : clusterSubring S) : F) ∈ clusterMonomials S :=
    ⟨U, hU, e + e, by simp [pow_add, Finset.prod_mul_distrib, he]⟩
  obtain ⟨W, ⟨hW, hWr⟩, hWe⟩ := hmon.subset ⟨a * a, hsq, rfl⟩
  exact ⟨T, W, hT, hW, hWr, (hmul a a V V T hV hV hT ha ha).symm.trans hWe.symm⟩

/-- **Proposition.** The cluster monomials of a categorified cluster algebra are linearly
independent, as they are the classes of pairwise different simple modules. -/
theorem linearIndependent_clusterMonomials (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (h : IsMonoidalCategorification C q p S Φ) :
    LinearIndependent ℤ (Subtype.val : clusterMonomials S → F) := by
  classical
  obtain ⟨⟨hinj, -, -, -, -⟩, hmon, -⟩ := h
  have hmem : ∀ z : clusterMonomials S, (z : F) ∈ clusterSubring S := fun z => by
    obtain ⟨T, hT, a, ha⟩ := z.2
    rw [← ha]
    exact prod_mem fun i _ => pow_mem
      (Subring.subset_closure (show T.1 i ∈ clusterVariables S from ⟨T, hT, i, rfl⟩)) _
  let lift : clusterMonomials S → clusterSubring S := fun z => ⟨z, hmem z⟩
  choose V hV hVe using fun z : clusterMonomials S =>
    hmon.subset (Set.mem_image_of_mem Φ (show lift z ∈ {a : clusterSubring S | (a : F) ∈ clusterMonomials S}
      from z.2))
  have hli := linearIndependent_of_simple hC hq V (fun z => (hV z).2.1) fun z w hzw =>
    Subtype.ext (congrArg (fun a : clusterSubring S => (a : F)) (show lift z = lift w from
      hinj (((hVe z).symm.trans hzw).trans (hVe w))))
  rw [linearIndependent_iff'] at hli ⊢
  intro s c hc
  refine hli s c ?_
  have h0 : ∑ z ∈ s, c z • (⟨z, hmem z⟩ : clusterSubring S) = 0 := Subtype.ext (by
    rw [AddSubmonoidClass.coe_finsetSum]
    simpa using hc)
  rw [← map_zero Φ, ← h0, map_sum]
  exact Finset.sum_congr rfl fun z _ => by rw [map_zsmul, hVe]

end Properties

end MonoidalCategorificationSanity

end QuantumGroup
