import Canon.RepresentationTheory.FiniteGroup.SplittingField
import Canon.RepresentationTheory.FiniteGroup.ModuleSeries.Lemmas
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Associator
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.SimpleModule.InjectiveProjective

namespace Module.SplittingFieldSanity

open Module TensorProduct

/-- The representation of a group `G` on `k[X]` from an action on `X` is a permutation
representation (the basis `X` is permuted).
Catches a basis chosen per `g`.
Catalogue: rt-def-permutation-representation. -/
theorem ofMulAction_isPermutation (k G X : Type*) [CommSemiring k] [Nontrivial k] [Group G]
    [MulAction G X] : (Representation.ofMulAction k G X).IsPermutation := by
  refine ⟨Set.range (MonoidAlgebra.basis X k), (MonoidAlgebra.basis X k).reindexRange,
    fun i => Module.Basis.reindexRange_apply _ i, fun g => ⟨?_, ?_, ?_⟩⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨g • x, by simp⟩
  · intro v _ w _ h
    have := congrArg (Representation.ofMulAction k G X g⁻¹) h
    simpa [← Module.End.mul_apply, ← map_mul] using this
  · rintro _ ⟨x, rfl⟩
    exact ⟨MonoidAlgebra.basis X k (g⁻¹ • x), ⟨_, rfl⟩, by simp⟩

/-- The sign representation of `ℤˣ = {±1}` on `ℚ`: `u` acts by multiplication by `u`. -/
def signRep : Representation ℚ ℤˣ ℚ where
  toFun u := (u : ℤ) • LinearMap.id
  map_one' := by ext; simp
  map_mul' u v := by ext; simp [mul_smul]

/-- The sign representation is not a permutation representation: `-1` acts by `-1`, and no
basis vector of `ℚ` is sent by `x ↦ -x` to a basis vector.
Catches any reading admitting `±1` scalars.
Catalogue: rt-def-permutation-representation. -/
theorem signRep_not_isPermutation : ¬ signRep.IsPermutation := by
  rintro ⟨s, b, hb, hg⟩
  obtain ⟨i⟩ := b.index_nonempty
  have hneg : -(i : ℚ) ∈ s := by
    have := (hg (-1)).mapsTo i.2
    simpa [signRep] using this
  have h1 : b.repr (i : ℚ) = Finsupp.single i 1 := by rw [← hb i, b.repr_self]
  have h2 : b.repr (-(i : ℚ)) = Finsupp.single ⟨_, hneg⟩ 1 := by
    have := b.repr_self ⟨_, hneg⟩
    rwa [hb] at this
  rw [map_neg, h1] at h2
  have := congrArg (fun f => f i) h2
  by_cases hij : (⟨_, hneg⟩ : s) = i
  · rw [hij] at this
    simp at this
    norm_num at this
  · simp [hij] at this

section Layers

variable (R S : Type*) [Ring R] [AddCommGroup S] [Module R S] [IsSimpleModule R S]

lemma radicalSeries_one_of_simple : radicalSeries R S 1 = ⊥ :=
  le_bot_iff.1 (inf_le_right.trans (sInf_le (show (⊥ : Submodule R S) ⋖ ⊤ from bot_covBy_top)))

/-- A simple module has exactly one nonzero radical layer, the head `S / Rad S = S`: layer `0`
is nonzero and layer `1` is zero.
Catches a layer index shifted by one.
Catalogue: rt-def-radical-layers-module. -/
theorem radicalLayer_of_simple :
    Nontrivial (RadicalLayer R S 0) ∧ Subsingleton (RadicalLayer R S 1) := by
  have := IsSimpleModule.nontrivial (R := R) (M := S)
  refine ⟨?_, ⟨fun a b => ?_⟩⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : S)
    refine ⟨⟨Submodule.Quotient.mk ⟨x, Submodule.mem_top⟩, 0, fun h => hx ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, radicalSeries_one_of_simple,
      Submodule.mem_bot] at h
    exact h
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    have ha := (Submodule.mem_bot R).1 ((radicalSeries_one_of_simple R S).le a.2)
    have hb := (Submodule.mem_bot R).1 ((radicalSeries_one_of_simple R S).le b.2)
    rw [show a = b from Subtype.ext (ha.trans hb.symm)]

lemma socle_eq_top_of_simple (M : Type*) [AddCommGroup M] [Module R M] [IsSimpleModule R M] :
    socle R M = ⊤ :=
  top_unique (le_sSup ((isSimpleModule_iff_isAtom).2 isAtom_top))

lemma socleSeries_one_of_simple : socleSeries R S 1 = ⊤ := by
  have : IsSimpleModule R (S ⧸ (⊥ : Submodule R S)) :=
    IsSimpleModule.congr (Submodule.quotEquivOfEqBot ⊥ rfl)
  rw [socleSeries_succ, socleSeries_zero, socle_eq_top_of_simple, Submodule.comap_top]

/-- A simple module has exactly one nonzero socle layer, the socle `Soc S = S`: layer `0` is
nonzero and layer `1` is zero.
Catches a layer index shifted by one.
Catalogue: rt-def-socle-layers-module. -/
theorem socleLayer_of_simple :
    Nontrivial (SocleLayer R S 0) ∧ Subsingleton (SocleLayer R S 1) := by
  have := IsSimpleModule.nontrivial (R := R) (M := S)
  refine ⟨?_, ⟨fun a b => ?_⟩⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : S)
    refine ⟨⟨Submodule.Quotient.mk ⟨x, by rw [socleSeries_one_of_simple]; trivial⟩, 0,
      fun h => hx ?_⟩⟩
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, socleSeries_zero,
      Submodule.mem_bot] at h
    exact h
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact (Submodule.Quotient.eq _).2
      (by rw [Submodule.mem_comap, socleSeries_one_of_simple]; trivial)

/-- The zero module has every radical layer zero.
Catches a carrier not built from `M`.
Catalogue: rt-def-radical-layers-module. -/
theorem radicalLayer_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M]
    (n : ℕ) : Subsingleton (RadicalLayer R M n) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [show a = b from Subtype.ext (Subsingleton.elim _ _)]⟩

/-- The zero module has every socle layer zero.
Catches a carrier not built from `M`.
Catalogue: rt-def-socle-layers-module. -/
theorem socleLayer_of_subsingleton (M : Type*) [AddCommGroup M] [Module R M] [Subsingleton M]
    (n : ℕ) : Subsingleton (SocleLayer R M n) :=
  ⟨fun a b => by
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [show a = b from Subtype.ext (Subsingleton.elim _ _)]⟩

end Layers

section Multiplicity

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma factor_equiv (F : Filtration R M) (i : Fin F.toRelSeries.length)
    (h1 : F.toRelSeries i.succ = ⊤) (h0 : F.toRelSeries i.castSucc = ⊥) :
    Nonempty (F.Factor i ≃ₗ[R] M) :=
  ⟨(Submodule.quotEquivOfEqBot _ (by rw [h0, Submodule.comap_bot, Submodule.ker_subtype])).trans
    (LinearEquiv.ofTop _ h1)⟩

lemma ends_of_simple [IsSimpleModule R M] (F : Filtration R M) (hF : F.IsCompositionSeries)
    (i : Fin F.toRelSeries.length) :
    F.toRelSeries i.succ = ⊤ ∧ F.toRelSeries i.castSucc = ⊥ := by
  have hp : ∃ x : F.toRelSeries i.succ,
      x ∉ (F.toRelSeries i.castSucc).comap (F.toRelSeries i.succ).subtype := by
    by_contra! h
    have := hF i
    obtain ⟨a, b, hab⟩ := (IsSimpleModule.nontrivial (R := R) (M := F.Factor i)).exists_pair_ne
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    exact hab ((Submodule.Quotient.eq _).2 (h _))
  obtain ⟨x, hx⟩ := hp
  rw [Submodule.mem_comap, Submodule.subtype_apply] at hx
  refine ⟨(IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun h => hx ?_,
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_right fun h => hx (by rw [h]; trivial)⟩
  rw [(Submodule.mem_bot R).1 (h.le x.2)]
  exact zero_mem _

lemma length_of_simple [IsSimpleModule R M] (F : Filtration R M) (hF : F.IsCompositionSeries) :
    F.toRelSeries.length = 1 := by
  rcases Nat.lt_trichotomy F.toRelSeries.length 1 with h | h | h
  · exfalso
    have e : (0 : Fin (F.toRelSeries.length + 1)) = Fin.last _ := Fin.ext (by simp; omega)
    have hb : F.toRelSeries.toFun 0 = ⊥ := F.head_eq_bot
    have ht : F.toRelSeries.toFun (Fin.last _) = ⊤ := F.last_eq_top
    rw [e] at hb
    exact bot_ne_top (hb.symm.trans ht)
  · exact h
  · exfalso
    have h0 := (ends_of_simple F hF ⟨0, by omega⟩).1
    have h1 := (ends_of_simple F hF ⟨1, by omega⟩).2
    have e : (⟨0, by omega⟩ : Fin F.toRelSeries.length).succ =
      (⟨1, by omega⟩ : Fin F.toRelSeries.length).castSucc := Fin.ext rfl
    rw [e, h1] at h0
    exact bot_ne_top h0

variable (R M) in
/-- The composition series `0 ⊂ M` of length one. -/
def twoStep : Filtration R M where
  toRelSeries := ⟨1, ![⊥, ⊤], fun i => by fin_cases i; simp⟩
  head_eq_bot := rfl
  last_eq_top := rfl

/-- A simple module `M` has multiplicity `1` in itself: `[M : S] = 1` for every `S ≅ M`.
Catches a count up to equality, not isomorphism.
Catalogue: rt-def-composition-factor-multiplicity. -/
theorem compositionMultiplicity_of_simple_of_equiv [IsSimpleModule R M] (S : Type*)
    [AddCommGroup S] [Module R S] (e : M ≃ₗ[R] S) : compositionMultiplicity R M S = 1 := by
  have hex : ∃ F : Filtration R M, F.IsCompositionSeries := by
    refine ⟨twoStep R M, fun i => ?_⟩
    have h1 : (twoStep R M).toRelSeries i.succ = ⊤ := by fin_cases i; rfl
    have h0 : (twoStep R M).toRelSeries i.castSucc = ⊥ := by fin_cases i; rfl
    exact IsSimpleModule.congr (factor_equiv _ i h1 h0).some
  rw [compositionMultiplicity, dif_pos hex]
  have hall : ∀ i, Nonempty (hex.choose.Factor i ≃ₗ[R] S) := fun i =>
    let ⟨h1, h0⟩ := ends_of_simple _ hex.choose_spec i
    ⟨(factor_equiv _ i h1 h0).some.trans e⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fin,
    length_of_simple _ hex.choose_spec]

/-- A simple module `M` has multiplicity `0` at every module `T` not isomorphic to it.
Catches counting every factor, the length.
Catalogue: rt-def-composition-factor-multiplicity. -/
theorem compositionMultiplicity_of_simple_eq_zero [IsSimpleModule R M] (T : Type*)
    [AddCommGroup T] [Module R T] (h : IsEmpty (M ≃ₗ[R] T)) :
    compositionMultiplicity R M T = 0 := by
  unfold compositionMultiplicity
  split_ifs with hex
  · have : IsEmpty {i // Nonempty (hex.choose.Factor i ≃ₗ[R] T)} := ⟨fun ⟨i, ⟨f⟩⟩ =>
      let ⟨h1, h0⟩ := ends_of_simple _ hex.choose_spec i
      h.false ((factor_equiv _ i h1 h0).some.symm.trans f)⟩
    exact Nat.card_of_isEmpty
  · rfl

end Multiplicity

/-- The identity of a projective module is a projective cover of it.
Catches a mis-stated kernel condition.
Catalogue: rt-def-projective-cover. -/
theorem isProjectiveCover_id (R P : Type*) [Ring R] [AddCommGroup P] [Module R P]
    [Module.Projective R P] : IsProjectiveCover (LinearMap.id : P →ₗ[R] P) :=
  ⟨inferInstance, Function.surjective_id, fun N hN => by rwa [LinearMap.ker_id, sup_bot_eq] at hN⟩

/-- `ℤ → ℤ/2` is a surjection from a projective module, but not a projective cover: its kernel
`2ℤ` is not superfluous, since `3ℤ + 2ℤ = ℤ` with `3ℤ ≠ ℤ`.
Catches a dropped superfluous-kernel condition.
Catalogue: rt-def-projective-cover. -/
theorem not_isProjectiveCover_int_zmod_two :
    ¬ IsProjectiveCover (Algebra.linearMap ℤ (ZMod 2)) := by
  rintro ⟨-, -, h⟩
  have h3 := h (Submodule.span ℤ {3}) (by
    refine eq_top_iff.2 fun x _ => Submodule.mem_sup.2 ⟨3 * x,
      Submodule.mem_span_singleton.2 ⟨x, by rw [smul_eq_mul, mul_comm]⟩, -2 * x, ?_, by ring⟩
    rw [LinearMap.mem_ker, Algebra.linearMap_apply, algebraMap_int_eq, eq_intCast]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).2 ⟨-x, by push_cast; ring⟩)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h3 ▸ Submodule.mem_top : (1 : ℤ) ∈ _)
  rw [smul_eq_mul] at ha
  omega

/-- `ℤ/2` is not projective over `ℤ` (a projective `ℤ`-module is flat, hence torsion-free, while
`2 • 1 = 0` in `ℤ/2`), so its identity, a surjection with zero kernel, is not a projective cover.
Catches a dropped projectivity condition.
Catalogue: rt-def-projective-cover.
Catalogue: rt-con-projective-cover. -/
theorem not_isProjectiveCover_id_zmod_two :
    ¬ IsProjectiveCover (LinearMap.id : ZMod 2 →ₗ[ℤ] ZMod 2) := by
  rintro ⟨hP, -, -⟩
  have h : (1 : ZMod 2) ∈ Submodule.torsion ℤ (ZMod 2) :=
    (Submodule.mem_torsion_iff _).2 ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, rfl⟩
  rw [Module.Flat.torsion_eq_bot] at h
  exact one_ne_zero ((Submodule.mem_bot ℤ).1 h)

section LocalCover

open IsLocalRing DualNumber

/-- Over a local ring `R`, the quotient map `R → R/m` onto the residue field is a projective
cover: a proper ideal lies in `m`, so `m` is superfluous.
Catches a kernel required to be zero.
Catalogue: rt-def-projective-cover. -/
theorem isProjectiveCover_mkQ_maximalIdeal (R : Type*) [CommRing R] [IsLocalRing R] :
    IsProjectiveCover (maximalIdeal R).mkQ := by
  refine ⟨inferInstance, Submodule.mkQ_surjective _, fun N hN => ?_⟩
  by_contra hNt
  rw [Submodule.ker_mkQ, sup_eq_right.2 (le_maximalIdeal hNt)] at hN
  exact (maximalIdeal.isMaximal R).ne_top hN

/-- The projective cover `𝔽₂[ε] → 𝔽₂[ε]/(ε) = 𝔽₂` of the trivial module over the dual numbers
`𝔽₂[ε] = 𝔽₂[x]/(x²) ≅ 𝔽₂[C₂]` (`x = g - 1`): the augmentation of the group algebra of a
`p`-group onto the trivial simple module, the regular module being its indecomposable projective
cover (Webb §7.3). The kernel `(ε)` is nonzero (`dualNumberCover_ker_ne_bot`).
Catalogue: rt-def-projective-cover. -/
def dualNumberCover :
    ProjectiveCover (ZMod 2)[ε] ((ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) where
  P := (ZMod 2)[ε]
  π := (maximalIdeal (ZMod 2)[ε]).mkQ
  isProjectiveCover := isProjectiveCover_mkQ_maximalIdeal _

/-- The cover `dualNumberCover` is not an isomorphism: `ε ≠ 0` lies in the kernel.
Catches a cover that must be an isomorphism.
Catalogue: rt-def-projective-cover. -/
theorem dualNumberCover_ker_ne_bot :
    LinearMap.ker (maximalIdeal (ZMod 2)[ε]).mkQ ≠ ⊥ := by
  rw [Submodule.ker_mkQ, maximalIdeal_eq_span_singleton_eps, Ne, Ideal.span_singleton_eq_bot]
  exact fun h => by simpa using congrArg TrivSqZeroExt.snd h

end LocalCover

/-- The zero ring has no simple modules, so its Cartan matrix is the empty matrix.
Catches an index set not built from maximal ideals.
Catalogue: rt-def-cartan-matrix-3. -/
theorem simpleIsoClass_isEmpty (A : Type*) [Ring A] [Subsingleton A] :
    IsEmpty (SimpleIsoClass A) :=
  ⟨fun s => Quot.ind (β := fun _ => False) (fun m => m.2.1 (Submodule.eq_top_iff'.2 fun x => by
    rw [Subsingleton.elim x 0]; exact zero_mem _)) s⟩

section Semisimple

variable (A : Type*) [Ring A] [IsSemisimpleRing A]

lemma cover_equiv {T : Type*} [AddCommGroup T] [Module A T] (C : ProjectiveCover A T) :
    Nonempty (C.P ≃ₗ[A] T) := by
  obtain ⟨-, hs, hk⟩ := C.isProjectiveCover
  obtain ⟨N, hN⟩ := exists_isCompl (LinearMap.ker C.π)
  have hNt : N = ⊤ := hk N (by rw [sup_comm]; exact hN.sup_eq_top)
  have hker : LinearMap.ker C.π = ⊥ := by
    have := hN.inf_eq_bot
    rwa [hNt, inf_top_eq] at this
  exact ⟨LinearEquiv.ofBijective C.π ⟨LinearMap.ker_eq_bot.1 hker, hs⟩⟩

/-- For a semisimple ring every simple module is its own projective cover, so the Cartan matrix
is the identity: `c_SS = 1` and `c_ST = 0` for `S ≇ T`.
Catches classes up to equality, unbundled covers.
Catalogue: rt-def-cartan-matrix-3. -/
theorem cartanMatrix_of_isSemisimpleRing :
    (∀ s, cartanMatrix A s s = 1) ∧ ∀ s t, s ≠ t → cartanMatrix A s t = 0 := by
  have hT : ∀ t : SimpleIsoClass A, Nonempty (ProjectiveCover A (A ⧸ (Quot.out t).1)) := by
    intro t
    have := Module.projective_of_isSemisimpleRing A (A ⧸ (Quot.out t).1)
    exact ⟨ProjectiveCover.mk (A ⧸ (Quot.out t).1) LinearMap.id (isProjectiveCover_id _ _)⟩
  have hsimple : ∀ t : SimpleIsoClass A, IsSimpleModule A (A ⧸ (Quot.out t).1) :=
    fun t => isSimpleModule_iff_isCoatom.2 (Quot.out t).2
  have entry : ∀ s t, cartanMatrix A s t =
      compositionMultiplicity A (hT t).some.P (A ⧸ (Quot.out s).1) := fun s t => by
    simp only [cartanMatrix]
    exact dif_pos (hT t)
  have hP : ∀ t, IsSimpleModule A (hT t).some.P := fun t =>
    have := hsimple t
    IsSimpleModule.congr (cover_equiv A _).some
  refine ⟨fun s => ?_, fun s t hst => ?_⟩
  · rw [entry]
    have := hP s
    exact compositionMultiplicity_of_simple_of_equiv _ (cover_equiv A _).some
  · rw [entry]
    have := hP t
    refine compositionMultiplicity_of_simple_eq_zero _ ⟨fun f => hst ?_⟩
    have r : Nonempty ((A ⧸ (Quot.out t).1) ≃ₗ[A] (A ⧸ (Quot.out s).1)) :=
      ⟨(cover_equiv A _).some.symm.trans f⟩
    exact (Quot.out_eq s).symm.trans ((Quot.sound r).symm.trans (Quot.out_eq t))

end Semisimple

section Series

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

lemma card_factor_mul (F : Filtration R M) (i : Fin F.toRelSeries.length) :
    Nat.card (F.Factor i) * Nat.card (F.toRelSeries i.castSucc) =
      Nat.card (F.toRelSeries i.succ) := by
  rw [Submodule.card_eq_card_quotient_mul_card
    ((F.toRelSeries i.castSucc).comap (F.toRelSeries i.succ).subtype), mul_comm,
    Nat.card_congr (Submodule.comapSubtypeEquivOfLe (F.toRelSeries.step i)).toEquiv]

/-- A module with two elements is simple. -/
lemma isSimpleModule_of_card_two (N : Type*) [AddCommGroup N] [Module R N]
    (h : Nat.card N = 2) : IsSimpleModule R N := by
  have : Fact (Nat.card N).Prime := ⟨h ▸ Nat.prime_two⟩
  have : Finite N := Nat.finite_of_card_ne_zero (by omega)
  have : Nontrivial N := Finite.one_lt_card_iff_nontrivial.1 (by omega)
  refine { eq_bot_or_eq_top := fun N' => ?_ }
  rcases N'.toAddSubgroup.eq_bot_or_eq_top_of_prime_card with h' | h'
  · exact Or.inl (Submodule.toAddSubgroup_injective h')
  · exact Or.inr (Submodule.toAddSubgroup_injective h')

variable (R M) in
/-- The filtration `0 ⊂ N ⊂ M` of length two. -/
def threeStep (N : Submodule R M) : Filtration R M where
  toRelSeries := ⟨2, ![⊥, N, ⊤], fun i => by fin_cases i <;> simp⟩
  head_eq_bot := rfl
  last_eq_top := rfl

lemma threeStep_isCompositionSeries (N : Submodule R M) (hN : Nat.card N = 2)
    (hM : Nat.card M = 4) : (threeStep R M N).IsCompositionSeries := by
  intro i
  apply isSimpleModule_of_card_two
  have := card_factor_mul (threeStep R M N) i
  fin_cases i
  · change _ * Nat.card (⊥ : Submodule R M) = Nat.card N at this
    rwa [show Nat.card (⊥ : Submodule R M) = 1 from Nat.card_unique, mul_one, hN] at this
  · change _ * Nat.card N = Nat.card (⊤ : Submodule R M) at this
    rw [hN, Nat.card_congr Submodule.topEquiv.toEquiv, hM] at this
    omega

end Series

section DualNumbers

open IsLocalRing DualNumber

variable {R : Type*} [CommRing R] [IsLocalRing R]

/-- Over a local ring every simple module is the residue field. -/
lemma simple_equiv_residue (N : Type*) [AddCommGroup N] [Module R N] [IsSimpleModule R N] :
    Nonempty (N ≃ₗ[R] R ⧸ maximalIdeal R) := by
  obtain ⟨I, hI, ⟨e⟩⟩ := (isSimpleModule_iff_quot_maximal (R := R) (M := N)).1 ‹_›
  exact ⟨e.trans (Submodule.quotEquivOfEq _ _ (eq_maximalIdeal hI))⟩

lemma card_dualNumber : Nat.card (ZMod 2)[ε] = 4 := by
  change Nat.card (ZMod 2 × ZMod 2) = 4
  rw [Nat.card_prod, Nat.card_zmod]

lemma card_residue_dualNumber :
    Nat.card ((ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) = 2 := by
  let φ := (TrivSqZeroExt.fstHom (ZMod 2) (ZMod 2) (ZMod 2)).toRingHom
  have hφ : Function.Surjective φ := fun r => ⟨TrivSqZeroExt.inl r, rfl⟩
  rw [← ker_eq_maximalIdeal φ hφ, Nat.card_congr (RingHom.quotientKerEquivOfSurjective hφ).toEquiv,
    Nat.card_zmod]

lemma card_maximalIdeal_dualNumber : Nat.card (maximalIdeal (ZMod 2)[ε]) = 2 := by
  have := Submodule.card_eq_card_quotient_mul_card (maximalIdeal (ZMod 2)[ε])
  rw [card_dualNumber, card_residue_dualNumber] at this
  omega

/-- Every composition series of a module `M` of order `4` over `𝔽₂[ε]` (the regular module, or
any module isomorphic to it) has length `2`, and each of its factors is the trivial module
`𝔽₂ = 𝔽₂[ε] ⧸ (ε)`. -/
lemma compositionSeries_of_card_four (M : Type*) [AddCommGroup M] [Module (ZMod 2)[ε] M]
    (hM : Nat.card M = 4) (F : Filtration (ZMod 2)[ε] M) (hF : F.IsCompositionSeries) :
    F.toRelSeries.length = 2 ∧
      ∀ i, Nonempty (F.Factor i ≃ₗ[(ZMod 2)[ε]] (ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) := by
  have hfac : ∀ i, Nonempty (F.Factor i ≃ₗ[(ZMod 2)[ε]] (ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) :=
    fun i => have := hF i; simple_equiv_residue _
  refine ⟨?_, hfac⟩
  have hcard : ∀ (k : ℕ) (hk : k < F.toRelSeries.length + 1),
      Nat.card (F.toRelSeries ⟨k, hk⟩) = 2 ^ k := by
    intro k
    induction k with
    | zero =>
      intro hk
      change Nat.card (F.toRelSeries.head) = 1
      rw [F.head_eq_bot, Nat.card_unique]
    | succ k ih =>
      intro hk
      have := card_factor_mul F ⟨k, by omega⟩
      rw [Nat.card_congr (hfac ⟨k, by omega⟩).some.toEquiv, card_residue_dualNumber] at this
      change 2 * Nat.card (F.toRelSeries ⟨k, by omega⟩) = _ at this
      rw [ih, ← pow_succ'] at this
      exact this.symm
  have := hcard _ (Nat.lt_succ_self _)
  change Nat.card (F.toRelSeries.last) = _ at this
  rw [F.last_eq_top, Nat.card_congr Submodule.topEquiv.toEquiv, hM,
    show (4 : ℕ) = 2 ^ 2 by norm_num] at this
  exact (Nat.pow_right_injective le_rfl this).symm

lemma compositionMultiplicity_of_card_four (M : Type*) [AddCommGroup M] [Module (ZMod 2)[ε] M]
    (hM : Nat.card M = 4) (N : Submodule (ZMod 2)[ε] M) (hN : Nat.card N = 2) (S : Type*)
    [AddCommGroup S] [Module (ZMod 2)[ε] S]
    (eS : ((ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) ≃ₗ[(ZMod 2)[ε]] S) :
    compositionMultiplicity (ZMod 2)[ε] M S = 2 := by
  have hex : ∃ F : Filtration (ZMod 2)[ε] M, F.IsCompositionSeries :=
    ⟨_, threeStep_isCompositionSeries N hN hM⟩
  rw [compositionMultiplicity, dif_pos hex]
  obtain ⟨hl, hfac⟩ := compositionSeries_of_card_four M hM _ hex.choose_spec
  have hall : ∀ i, Nonempty (hex.choose.Factor i ≃ₗ[(ZMod 2)[ε]] S) :=
    fun i => ⟨(hfac i).some.trans eS⟩
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall), Nat.card_eq_fintype_card, Fintype.card_fin, hl]

/-- The trivial module `𝔽₂ = 𝔽₂[ε] ⧸ (ε)` has multiplicity `2` in the regular module of
`𝔽₂[ε] ≅ 𝔽₂[C₂]` (`ε = g - 1`): the formula `[kH : k] = |H|` for the `2`-group `H = C₂`. Every
composition series of the regular module has two factors, both `≅ 𝔽₂`
(`compositionSeries_of_card_four`), and the multiplicity is computed from such a series.
Catches a multiplicity capped at one or read off the head.
Catalogue: rt-def-composition-factor-multiplicity. -/
theorem compositionMultiplicity_dualNumber_residue :
    compositionMultiplicity (ZMod 2)[ε] (ZMod 2)[ε]
      ((ZMod 2)[ε] ⧸ maximalIdeal (ZMod 2)[ε]) = 2 :=
  compositionMultiplicity_of_card_four _ card_dualNumber _ card_maximalIdeal_dualNumber _
    (LinearEquiv.refl _ _)

lemma range_sup_ker_eq_top {S P Q N : Type*} [Ring S] [AddCommGroup P] [Module S P]
    [AddCommGroup Q] [Module S Q] [AddCommGroup N] [Module S N] (π : P →ₗ[S] N)
    (h : Q →ₗ[S] P) (hh : Function.Surjective (π ∘ₗ h)) :
    LinearMap.range h ⊔ LinearMap.ker π = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨q, hq⟩ := hh (π x)
  refine Submodule.mem_sup.2 ⟨h q, ⟨q, rfl⟩, x - h q, ?_, add_sub_cancel _ _⟩
  rw [LinearMap.mem_ker, map_sub, ← LinearMap.comp_apply, hq, sub_self]

/-- Over a finite local ring `R`, every projective cover of the residue field `R ⧸ m` is `≅ R`:
lift `π` and `R → R ⧸ m` through each other; both kernels are superfluous, so the composite
`R → P → R` is surjective, hence bijective. -/
lemma projectiveCover_residue_equiv (R : Type*) [CommRing R] [IsLocalRing R] [Finite R]
    {J : Ideal R} (hJ : IsCoatom J) (C : ProjectiveCover R (R ⧸ J)) :
    Nonempty (C.P ≃ₗ[R] R) := by
  obtain rfl : J = maximalIdeal R := eq_maximalIdeal (Ideal.isMaximal_def.2 hJ)
  obtain ⟨hP, hs, hk⟩ := C.isProjectiveCover
  obtain ⟨-, -, hm⟩ := isProjectiveCover_mkQ_maximalIdeal R
  obtain ⟨f, hf⟩ := Module.projective_lifting_property (maximalIdeal R).mkQ C.π
    (Submodule.mkQ_surjective _)
  obtain ⟨g, hg⟩ := Module.projective_lifting_property C.π (maximalIdeal R).mkQ hs
  have hgs : Function.Surjective g := LinearMap.range_eq_top.1
    (hk _ (range_sup_ker_eq_top _ _ (hg ▸ Submodule.mkQ_surjective _)))
  have hfg : Function.Surjective (f ∘ₗ g) := by
    refine LinearMap.range_eq_top.1 (hm _ (range_sup_ker_eq_top _ _ ?_))
    rw [← LinearMap.comp_assoc, hf, hg]
    exact Submodule.mkQ_surjective _
  have hgi : Function.Injective g := Function.Injective.of_comp (f := f)
    (by rw [← LinearMap.coe_comp]; exact Finite.injective_iff_surjective.2 hfg)
  exact ⟨(LinearEquiv.ofBijective g ⟨hgi, hgs⟩).symm⟩

/-- `𝔽₂[ε] ≅ 𝔽₂[C₂]` has exactly one isomorphism class `s` of simple modules, the trivial module
`𝔽₂`, and its Cartan entry is `c_ss = [P_s : 𝔽₂] = 2`: the projective cover of `𝔽₂` is the regular
module (every projective cover of `𝔽₂` is `≅ 𝔽₂[ε]`, `projectiveCover_residue_equiv`), of
composition length `2`. The Cartan matrix of this non-semisimple algebra is `(2)`, not the
identity.
Catches multiplicities read in `T`, not in `P_T`.
Catalogue: rt-def-cartan-matrix-3. -/
theorem cartanMatrix_dualNumber :
    ∃ s : SimpleIsoClass (ZMod 2)[ε], (∀ t, t = s) ∧ cartanMatrix (ZMod 2)[ε] s s = 2 := by
  have hJ : ∀ t : SimpleIsoClass (ZMod 2)[ε], (Quot.out t).1 = maximalIdeal _ :=
    fun t => eq_maximalIdeal (Ideal.isMaximal_def.2 (Quot.out t).2)
  let s : SimpleIsoClass (ZMod 2)[ε] := Quot.mk _ ⟨_, (maximalIdeal.isMaximal _).out⟩
  refine ⟨s, fun t => ?_, ?_⟩
  · rw [← Quot.out_eq t]
    exact congrArg (Quot.mk _) (Subtype.ext (hJ t))
  have hT : Nonempty (ProjectiveCover (ZMod 2)[ε] ((ZMod 2)[ε] ⧸ (Quot.out s).1)) := by
    rw [hJ]; exact ⟨dualNumberCover⟩
  have entry : cartanMatrix (ZMod 2)[ε] s s =
      compositionMultiplicity (ZMod 2)[ε] hT.some.P ((ZMod 2)[ε] ⧸ (Quot.out s).1) := by
    simp only [cartanMatrix]
    exact dif_pos hT
  rw [entry]
  have : Finite (ZMod 2)[ε] := Nat.finite_of_card_ne_zero (by rw [card_dualNumber]; norm_num)
  obtain ⟨e⟩ := projectiveCover_residue_equiv _ (Quot.out s).2 hT.some
  refine compositionMultiplicity_of_card_four _ ?_
    (Submodule.map e.symm.toLinearMap (maximalIdeal (ZMod 2)[ε])) ?_ _
    (Submodule.quotEquivOfEq _ _ (hJ s).symm)
  · rw [Nat.card_congr e.toEquiv, card_dualNumber]
  · rw [← Nat.card_congr (e.symm.submoduleMap _).toEquiv, card_maximalIdeal_dualNumber]

end DualNumbers

section AbsolutelySimple

lemma baseChangeAction_tmul {F A U : Type*} [Field F] [Ring A] [Algebra F A] [AddCommGroup U]
    [Module A U] [Module F U] [IsScalarTower F A U] (E : Type*) [Field E] [Algebra F E]
    (e e' : E) (a : A) (u : U) :
    baseChangeAction F E A U (e ⊗ₜ a) (e' ⊗ₜ u) = (e * e') ⊗ₜ (a • u) := by
  change e • (LinearMap.baseChange E (Algebra.lsmul F F U a) (e' ⊗ₜ u)) = _
  rw [LinearMap.baseChange_tmul, Algebra.lsmul_apply, TensorProduct.smul_tmul', smul_eq_mul]

/-- A commutative `ℝ`-algebra `B` with a square root `j` of `-1` mapping to `i` under some
`ψ : B → ℂ` is not absolutely simple over itself (taken as `ULift B`, so that the action of
`ℂ ⊗_ℝ B` on `ℂ ⊗_ℝ U` is not confused with multiplication): in `ℂ ⊗_ℝ B` the element
`i ⊗ 1 - 1 ⊗ j` is a nonzero zero divisor. -/
lemma not_isAbsolutelySimple_of_sqrt_neg_one (B : Type) [CommRing B] [Algebra ℝ B]
    (ψ : B →ₐ[ℝ] ℂ) (j : B) (hj : ψ j = Complex.I) (hjj : j * j = -1) :
    ¬ IsAbsolutelySimple ℝ B (ULift.{0} B) := by
  rintro ⟨-, h⟩
  let _ := Module.compHom (ℂ ⊗[ℝ] ULift.{0} B) (baseChangeAction ℝ ℂ B (ULift.{0} B)).toRingHom
  have hC : IsSimpleModule (ℂ ⊗[ℝ] B) (ℂ ⊗[ℝ] ULift.{0} B) := h ℂ
  have hsmul : ∀ (y : ℂ ⊗[ℝ] B) (x : ℂ ⊗[ℝ] ULift.{0} B),
      y • x = baseChangeAction ℝ ℂ B (ULift.{0} B) y x := fun _ _ => rfl
  have hsm : ∀ a b : B, a • (ULift.up b : ULift.{0} B) = ULift.up (a * b) := fun _ _ => rfl
  have hneg : ∀ b : B, (ULift.up (-b) : ULift.{0} B) = -ULift.up b := fun _ => rfl
  let ψ' : ULift.{0} B →ₗ[ℝ] ℂ := ψ.toLinearMap.comp (ULift.moduleEquiv.{0}).toLinearMap
  have hψ' : ∀ b, ψ' (ULift.up b) = ψ b := fun _ => rfl
  let m : ℂ ⊗[ℝ] B := Complex.I ⊗ₜ 1 - 1 ⊗ₜ j
  let K := LinearMap.ker (LinearMap.lsmul (ℂ ⊗[ℝ] B) (ℂ ⊗[ℝ] ULift.{0} B) m)
  have hm1 : m • (1 ⊗ₜ[ℝ] ULift.up (1 : B) : ℂ ⊗[ℝ] ULift.{0} B) =
      Complex.I ⊗ₜ ULift.up 1 - 1 ⊗ₜ ULift.up j := by
    simp only [m, hsmul, map_sub, LinearMap.sub_apply, baseChangeAction_tmul, hsm, mul_one]
  have hmx : m • (Complex.I ⊗ₜ[ℝ] ULift.up (1 : B) + 1 ⊗ₜ ULift.up j) = 0 := by
    simp only [m, hsmul, map_sub, map_add, LinearMap.sub_apply, baseChangeAction_tmul, hsm,
      Complex.I_mul_I, hjj, mul_one, one_mul, hneg, TensorProduct.neg_tmul,
      TensorProduct.tmul_neg]
    abel
  let Φ : ℂ ⊗[ℝ] ULift.{0} B →ₗ[ℝ] ℂ :=
    TensorProduct.lift ((LinearMap.mul ℝ ℂ).compl₂ (Complex.conjAe.toLinearMap.comp ψ'))
  let Ψ : ℂ ⊗[ℝ] ULift.{0} B →ₗ[ℝ] ℂ := TensorProduct.lift ((LinearMap.mul ℝ ℂ).compl₂ ψ')
  rcases IsSimpleOrder.eq_bot_or_eq_top K with hK | hK
  · have hx : Complex.I ⊗ₜ[ℝ] ULift.up (1 : B) + 1 ⊗ₜ ULift.up j ∈ K := by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply]
      exact hmx
    rw [hK, Submodule.mem_bot] at hx
    have := congrArg (fun z => (Ψ z).im) hx
    norm_num [Ψ, hψ', hj] at this
  · have hx : (1 ⊗ₜ[ℝ] ULift.up (1 : B) : ℂ ⊗[ℝ] ULift.{0} B) ∈ K := hK ▸ Submodule.mem_top
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, hm1] at hx
    have := congrArg (fun z => (Φ z).im) hx
    norm_num [Φ, hψ', hj] at this

/-- `ℂ` is a simple module over the `ℝ`-algebra `ℂ`, but not absolutely simple:
`ℂ ⊗_ℝ ℂ ≅ ℂ × ℂ` is not a simple `ℂ ⊗_ℝ ℂ`-module.
Catches simplicity over SOME extension only.
Catalogue: rt-def-absolutely-simple-module. -/
theorem not_isAbsolutelySimple_complex : ¬ IsAbsolutelySimple ℝ ℂ (ULift.{0} ℂ) :=
  not_isAbsolutelySimple_of_sqrt_neg_one ℂ (AlgHom.id ℝ ℂ) Complex.I rfl Complex.I_mul_I

/-- A field `F` is an absolutely simple module over the `F`-algebra `F`: `E ⊗_F F ≅ E` is simple
over itself for every extension `E`.
Catches a definition admitting nothing.
Catalogue: rt-def-absolutely-simple-module. -/
theorem isAbsolutelySimple_self (F : Type*) [Field F] : IsAbsolutelySimple F F F := by
  refine ⟨inferInstance, fun E _ _ => ?_⟩
  let _ := Module.compHom (E ⊗[F] F) (baseChangeAction F E F F).toRingHom
  show IsSimpleModule (E ⊗[F] F) (E ⊗[F] F)
  have hrepr : ∀ z : E ⊗[F] F, ∃ e : E, z = e ⊗ₜ 1 := fun z =>
    ⟨TensorProduct.rid F E z, by rw [← TensorProduct.rid_symm_apply, LinearEquiv.symm_apply_apply]⟩
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨1 ⊗ₜ 1, 0, fun h => ?_⟩⟩, fun x hx z => ?_⟩
  · have := congrArg (TensorProduct.rid F E) h
    simp at this
  · obtain ⟨e, rfl⟩ := hrepr x
    obtain ⟨e', rfl⟩ := hrepr z
    have he : e ≠ 0 := by rintro rfl; exact hx (TensorProduct.zero_tmul _ _)
    refine ⟨(e' * e⁻¹) ⊗ₜ 1, ?_⟩
    rw [LinearMap.toSpanSingleton_apply]
    change baseChangeAction F E F F _ _ = _
    rw [baseChangeAction_tmul, inv_mul_cancel_right₀ he, one_smul]

/-- The rank-one endomorphism `v ↦ vᵢ • w` of `F^ι`, base-changed and scaled by `c`, sends
`x ∈ E ⊗_F F^ι` to `c xᵢ ⊗ w`, where `xᵢ` is the `i`-th coordinate of `x` in the standard basis. -/
lemma baseChangeAction_smulRight_proj (F ι E : Type*) [Field F] [Fintype ι] [DecidableEq ι]
    [Field E] [Algebra F E] (c : E) (i : ι) (w : ι → F) (x : E ⊗[F] (ι → F)) :
    baseChangeAction F E (Module.End F (ι → F)) (ι → F)
        (c ⊗ₜ (LinearMap.proj i : (ι → F) →ₗ[F] F).smulRight w) x =
      (c * ((Pi.basisFun F ι).baseChange E).repr x i) ⊗ₜ w := by
  induction x using TensorProduct.induction_on with
  | zero => rw [map_zero, map_zero, Finsupp.zero_apply, mul_zero, zero_tmul]
  | tmul e v =>
    rw [baseChangeAction_tmul, Basis.baseChange_repr_tmul, Pi.basisFun_repr,
      Module.End.smul_def, LinearMap.smulRight_apply, LinearMap.proj_apply, ← smul_tmul,
      mul_smul_comm]
  | add x y hx hy => rw [map_add, hx, hy, map_add, Finsupp.add_apply, mul_add, add_tmul]

/-- The natural module `F^ι` (`ι` finite and nonempty) of `End_F(F^ι) ≅ M_n(F)` is absolutely
simple: for `x ≠ 0` in `E ⊗_F F^ι`, pick a coordinate `xᵢ ≠ 0`; the element
`e xᵢ⁻¹ ⊗ (v ↦ vᵢ • w)` of `E ⊗_F End_F(F^ι)` sends `x` to `e ⊗ w`, and these span. -/
theorem isAbsolutelySimple_end_pi (F ι : Type*) [Field F] [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : IsAbsolutelySimple F (Module.End F (ι → F)) (ι → F) := by
  refine ⟨inferInstance, fun E _ _ => ?_⟩
  let _ := Module.compHom (E ⊗[F] (ι → F))
    (baseChangeAction F E (Module.End F (ι → F)) (ι → F)).toRingHom
  let b := (Pi.basisFun F ι).baseChange E
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨b i₀, 0, b.ne_zero i₀⟩⟩, fun x hx z => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    exact hx (b.repr.map_eq_zero_iff.1 (Finsupp.ext h))
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, zero_smul _ _⟩
  | tmul e w =>
    refine ⟨(e * (b.repr x i)⁻¹) ⊗ₜ (LinearMap.proj i : (ι → F) →ₗ[F] F).smulRight w, ?_⟩
    rw [LinearMap.toSpanSingleton_apply]
    change baseChangeAction F E _ _ _ _ = _
    rw [baseChangeAction_smulRight_proj, inv_mul_cancel_right₀ hi]
  | add z z' hz hz' =>
    obtain ⟨y, hy⟩ := hz
    obtain ⟨y', hy'⟩ := hz'
    exact ⟨y + y', by rw [map_add, hy, hy']⟩

/-- Webb, Example 9.2.3, at `n = 2`: the simple module `F²` of
`End_F(F²) ≅ M₂(F)` is absolutely simple. It is two-dimensional over `F`, so absolute simplicity
is not the same as being simple of `F`-dimension one.
Catches 'simple of `F`-dimension one'.
Catalogue: rt-def-absolutely-simple-module. -/
theorem isAbsolutelySimple_end_fin_two (F : Type*) [Field F] :
    IsAbsolutelySimple F (Module.End F (Fin 2 → F)) (Fin 2 → F) :=
  isAbsolutelySimple_end_pi F (Fin 2)

/-- A simple `A`-module `U` of `F`-dimension one is absolutely simple: `E ⊗_F U = E ⊗ u₀` is
one-dimensional over `E`, and `E ⊗_F A` acts on it through the scalars `e ⊗ 1`. -/
theorem isAbsolutelySimple_of_finrank_eq_one {F A U : Type*} [Field F] [Ring A] [Algebra F A]
    [AddCommGroup U] [Module A U] [Module F U] [IsScalarTower F A U] [IsSimpleModule A U]
    (h : finrank F U = 1) : IsAbsolutelySimple F A U := by
  refine ⟨inferInstance, fun E _ _ => ?_⟩
  let _ := Module.compHom (E ⊗[F] U) (baseChangeAction F E A U).toRingHom
  have : Module.Finite F U := Module.finite_of_finrank_eq_succ h
  let u₀ := finBasisOfFinrankEq F U h 0
  let b := (finBasisOfFinrankEq F U h).baseChange E
  have hrepr : ∀ z : E ⊗[F] U, ∃ e : E, z = e ⊗ₜ u₀ := fun z =>
    ⟨b.repr z 0, by
      conv_lhs => rw [← b.sum_repr z]
      rw [Fin.sum_univ_one, Basis.baseChange_apply, smul_tmul', smul_eq_mul, mul_one]⟩
  rw [isSimpleModule_iff_toSpanSingleton_surjective]
  refine ⟨⟨⟨b 0, 0, b.ne_zero 0⟩⟩, fun x hx z => ?_⟩
  obtain ⟨e, rfl⟩ := hrepr x
  obtain ⟨e', rfl⟩ := hrepr z
  have he : e ≠ 0 := by rintro rfl; exact hx (zero_tmul _ _)
  refine ⟨(e' * e⁻¹) ⊗ₜ 1, ?_⟩
  rw [LinearMap.toSpanSingleton_apply]
  change baseChangeAction F E A U _ _ = _
  rw [baseChangeAction_tmul, inv_mul_cancel_right₀ he, one_smul]

/-- Every field is a splitting field for the zero algebra, which has no simple modules.
Checks that the definition holds vacuously when there are no simple modules.
Catalogue: rt-def-splitting-field. -/
theorem isSplittingFieldFor_punit (F E : Type) [Field F] [Field E] [Algebra F E] :
    Algebra.IsSplittingFieldFor F E PUnit := by
  intro U _ _ _ _ hU
  have : Subsingleton (E ⊗[F] PUnit) := ⟨fun a b => by
    have h0 : ∀ z : E ⊗[F] PUnit, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul e p => rw [Subsingleton.elim p 0, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    rw [h0 a, h0 b]⟩
  have := Module.subsingleton (E ⊗[F] PUnit) U
  exact absurd hU.nontrivial (not_nontrivial U)

/-- `ℝ` is not a splitting field for the `ℝ`-algebra `ℂ`: the simple `ℝ ⊗_ℝ ℂ`-module
`ℝ ⊗_ℝ ℂ ≅ ℂ` is not absolutely simple.
Catches a quantifier read as existential.
Catalogue: rt-def-splitting-field. -/
theorem not_isSplittingFieldFor_real_complex : ¬ Algebra.IsSplittingFieldFor ℝ ℝ ℂ := by
  intro h
  let e := Algebra.TensorProduct.lid ℝ ℂ
  have hs : IsSimpleModule (ℝ ⊗[ℝ] ℂ) (ULift.{0} (ℝ ⊗[ℝ] ℂ)) := by
    have : IsSimpleModule (ℝ ⊗[ℝ] ℂ) (ℝ ⊗[ℝ] ℂ) := by
      rw [isSimpleModule_self_iff_isUnit]
      refine ⟨e.symm.injective.nontrivial, fun x hx => ?_⟩
      have hex : e x ≠ 0 := fun h0 => hx (e.injective (h0.trans (map_zero e).symm))
      simpa using (Ne.isUnit hex).map e.symm
    exact IsSimpleModule.congr ULift.moduleEquiv
  refine not_isAbsolutelySimple_of_sqrt_neg_one (ℝ ⊗[ℝ] ℂ) e.toAlgHom (1 ⊗ₜ Complex.I)
    (by simp [e]) ?_ (h _ hs)
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, Complex.I_mul_I, TensorProduct.tmul_neg,
    ← Algebra.TensorProduct.one_def]

/-- A field `F` is a splitting field for the `F`-algebra `F`, a case in which simple modules
exist: `F ⊗_F F ≅ F` acts on a simple module `U` through `F`-scalars, so `U` is one-dimensional
over `F`, hence absolutely simple (`isAbsolutelySimple_of_finrank_eq_one`).
Catches a definition admitting no algebra with simples.
Catalogue: rt-def-splitting-field. -/
theorem isSplittingFieldFor_self (F : Type*) [Field F] : Algebra.IsSplittingFieldFor F F F := by
  intro U _ _ _ _ hU
  refine isAbsolutelySimple_of_finrank_eq_one ?_
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  rw [finrank_eq_one_iff_of_nonzero' u hu]
  intro w
  obtain ⟨y, rfl⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.1 hU).2 u hu w
  refine ⟨Algebra.TensorProduct.lid F F y, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, ← algebraMap_smul (F ⊗[F] F),
    ← (Algebra.TensorProduct.lid F F).symm.commutes, Algebra.algebraMap_self_apply,
    AlgEquiv.symm_apply_apply]

/-- On a simple module over the commutative ring `ℂ ⊗_ℝ ℂ`, `1 ⊗ i` acts as `j ⊗ 1` for some
`j ∈ ℂ`: `(1 ⊗ i - i ⊗ 1)(1 ⊗ i + i ⊗ 1) = 0`, and by Schur's lemma the first factor acts by `0`
(`j = i`) or injectively, and then the second acts by `0` (`j = -i`). -/
lemma exists_tmul_I_smul_eq (U : Type*) [AddCommGroup U] [Module (ℂ ⊗[ℝ] ℂ) U]
    [IsSimpleModule (ℂ ⊗[ℝ] ℂ) U] :
    ∃ j : ℂ, ∀ u : U, ((1 : ℂ) ⊗ₜ[ℝ] Complex.I) • u = (j ⊗ₜ[ℝ] (1 : ℂ)) • u := by
  let m : ℂ ⊗[ℝ] ℂ := 1 ⊗ₜ Complex.I - Complex.I ⊗ₜ 1
  let p : ℂ ⊗[ℝ] ℂ := 1 ⊗ₜ Complex.I + Complex.I ⊗ₜ 1
  have hmp : m * p = 0 := by
    have : m * p =
        (1 ⊗ₜ Complex.I) * (1 ⊗ₜ Complex.I) - (Complex.I ⊗ₜ 1) * (Complex.I ⊗ₜ 1) := by
      simp only [m, p]; ring
    rw [this, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
      Complex.I_mul_I, mul_one, TensorProduct.tmul_neg, TensorProduct.neg_tmul, sub_self]
  rcases IsSimpleOrder.eq_bot_or_eq_top
    (LinearMap.ker (LinearMap.lsmul (ℂ ⊗[ℝ] ℂ) U m)) with hK | hK
  · refine ⟨-Complex.I, fun u => ?_⟩
    have hu : p • u ∈ LinearMap.ker (LinearMap.lsmul (ℂ ⊗[ℝ] ℂ) U m) := by
      rw [LinearMap.mem_ker, LinearMap.lsmul_apply, ← mul_smul, hmp]
      exact zero_smul (ℂ ⊗[ℝ] ℂ) u
    rw [hK, Submodule.mem_bot, add_smul, add_eq_zero_iff_eq_neg] at hu
    rw [hu, TensorProduct.neg_tmul, neg_smul]
  · refine ⟨Complex.I, fun u => ?_⟩
    have hu : u ∈ LinearMap.ker (LinearMap.lsmul (ℂ ⊗[ℝ] ℂ) U m) := hK ▸ Submodule.mem_top
    rwa [LinearMap.mem_ker, LinearMap.lsmul_apply, sub_smul, sub_eq_zero] at hu

/-- On a simple `ℂ ⊗_ℝ ℂ`-module every element acts as a scalar `e ⊗ 1`: `e ⊗ (x + y i)` acts
as `(x e + y e j) ⊗ 1`, with `j` from `exists_tmul_I_smul_eq`. -/
lemma exists_tmul_one_smul_eq (U : Type*) [AddCommGroup U] [Module (ℂ ⊗[ℝ] ℂ) U]
    [IsSimpleModule (ℂ ⊗[ℝ] ℂ) U] (b : ℂ ⊗[ℝ] ℂ) :
    ∃ e : ℂ, ∀ u : U, b • u = (e ⊗ₜ[ℝ] (1 : ℂ)) • u := by
  obtain ⟨j, hj⟩ := exists_tmul_I_smul_eq U
  induction b using TensorProduct.induction_on with
  | zero => exact ⟨0, fun u => by rw [zero_tmul]⟩
  | tmul e c =>
    refine ⟨c.re • e + c.im • e * j, fun u => ?_⟩
    have hc : c = c.re • (1 : ℂ) + c.im • Complex.I := by
      rw [Complex.real_smul, Complex.real_smul, mul_one, Complex.re_add_im]
    have he : e ⊗ₜ[ℝ] c = (c.re • e) ⊗ₜ[ℝ] (1 : ℂ) +
        ((c.im • e) ⊗ₜ[ℝ] (1 : ℂ)) * ((1 : ℂ) ⊗ₜ[ℝ] Complex.I) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, TensorProduct.smul_tmul,
        TensorProduct.smul_tmul, ← TensorProduct.tmul_add, ← hc]
    rw [he, add_smul, mul_smul, hj, ← mul_smul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      ← add_smul, ← TensorProduct.add_tmul]
  | add x y hx hy =>
    obtain ⟨e, he⟩ := hx
    obtain ⟨e', he'⟩ := hy
    exact ⟨e + e', fun u => by rw [add_smul, he, he', add_tmul, add_smul]⟩

/-- `ℂ` is a splitting field for the `ℝ`-algebra `ℂ`, although `ℝ` is not
(`not_isSplittingFieldFor_real_complex`): `ℂ ⊗_ℝ ℂ ≅ ℂ × ℂ` acts on each of its simple modules
`U` through the scalars `e ⊗ 1` (`exists_tmul_one_smul_eq`), so `U` is one-dimensional over `ℂ`,
hence absolutely simple (`isAbsolutelySimple_of_finrank_eq_one`). The base change `E ⊗_F A` with
`E ≠ F` matters: every simple `A`-module is absolutely simple over `F` fails here.
Catches a definition ignoring the extension `E`.
Catalogue: rt-def-splitting-field. -/
theorem isSplittingFieldFor_real_complex_complex : Algebra.IsSplittingFieldFor ℝ ℂ ℂ := by
  intro U _ _ _ _ hU
  refine isAbsolutelySimple_of_finrank_eq_one ?_
  have := hU.nontrivial
  obtain ⟨u, hu⟩ := exists_ne (0 : U)
  rw [finrank_eq_one_iff_of_nonzero' u hu]
  intro w
  obtain ⟨b, rfl⟩ := (isSimpleModule_iff_toSpanSingleton_surjective.1 hU).2 u hu w
  obtain ⟨e, he⟩ := exists_tmul_one_smul_eq U b
  refine ⟨e, ?_⟩
  rw [LinearMap.toSpanSingleton_apply, he, ← smul_one_smul (ℂ ⊗[ℝ] ℂ) e u,
    Algebra.TensorProduct.one_def, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end AbsolutelySimple

/-- A semisimple ring (a field, or `k[G]` with `|G|` invertible in `k`) is self-injective:
every module is both projective and injective.
Catches a one-directional or inverted reading.
Catalogue: rt-def-self-injective-algebra. -/
theorem isQuasiFrobeniusRing_of_isSemisimpleRing (A : Type*) [Ring A] [IsSemisimpleRing A] :
    IsLeftQuasiFrobeniusRing A := fun M _ _ =>
  ⟨fun _ => Module.injective_of_isSemisimpleRing A M,
    fun _ => Module.projective_of_isSemisimpleRing A M⟩

/-- `ℤ` is not self-injective: the projective module `ℤ` is not injective, since the identity of
`2ℤ ≅ ℤ` does not extend to `ℤ`.
Catches 'the regular module is projective'.
Catalogue: rt-def-self-injective-algebra. -/
theorem not_isQuasiFrobeniusRing_int : ¬ IsLeftQuasiFrobeniusRing ℤ := by
  intro h
  have hi : Module.Injective ℤ ℤ := (h ℤ).1 inferInstance
  obtain ⟨g, hg⟩ := hi.out (LinearMap.lsmul ℤ ℤ 2)
    (fun a b hab => by simp only [LinearMap.lsmul_apply, smul_eq_mul] at hab; omega) LinearMap.id
  have := hg 1
  rw [LinearMap.lsmul_apply, map_smul, LinearMap.id_apply, smul_eq_mul] at this
  omega

end Module.SplittingFieldSanity
