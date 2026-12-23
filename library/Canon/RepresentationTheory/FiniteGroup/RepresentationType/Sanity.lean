import Canon.Lemmas.ComplementaryLemmas.StringModule
import Canon.RepresentationTheory.FiniteGroup.RepresentationType
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.SetTheory.Cardinal.Finite

universe u

open CategoryTheory Limits Polynomial ModuleCat

noncomputable section

namespace RepresentationTypeSanity

/-- A simple module is indecomposable in `ModuleCat`. -/
theorem indecomposable_of_isSimpleModule {R : Type u} [Ring R] (M : ModuleCat.{u} R)
    [IsSimpleModule R M] : Indecomposable M :=
  have : Simple M := (simple_iff_isSimpleModule' M).2 inferInstance
  indecomposable_of_simple M

/-- Over a field, every indecomposable module is isomorphic to `k`. -/
theorem iso_of_indecomposable_field {k : Type u} [Field k] (M : ModuleCat.{u} k)
    (hM : Indecomposable M) : Nonempty (M ≅ ModuleCat.of k k) := by
  obtain ⟨hnz, h⟩ := hM
  have : Nontrivial M := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    exact hnz (ModuleCat.isZero_of_subsingleton M)
  obtain ⟨v, hv⟩ := exists_ne (0 : M)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (k ∙ v)
  let e : M ≃ₗ[k] (k ∙ v) × W := (Submodule.prodEquivOfIsCompl _ _ hW).symm
  rcases h (ModuleCat.of k (k ∙ v)) (ModuleCat.of k W)
    (e.toModuleIso ≪≫ (biprodIsoProd (ModuleCat.of k (k ∙ v)) (ModuleCat.of k W)).symm) with h1 | h2
  · exfalso
    have := (ModuleCat.isZero_iff_subsingleton.1 h1).elim
      (⟨v, Submodule.mem_span_singleton_self v⟩ : k ∙ v) 0
    exact hv (congrArg Subtype.val this)
  · have hW0 : W = ⊥ := by
      have := ModuleCat.isZero_iff_subsingleton.1 h2
      exact (Submodule.eq_bot_iff W).2 fun x hx =>
        congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : W) 0)
    have htop : k ∙ v = ⊤ := by simpa [hW0] using hW.sup_eq_top
    exact ⟨((LinearEquiv.ofTop _ htop).symm.trans
      (LinearEquiv.toSpanNonzeroSingleton k M v hv).symm).toModuleIso⟩

/-- `k` is an indecomposable `k`-module. -/
theorem indecomposable_self (k : Type u) [Field k] : Indecomposable (ModuleCat.of k k) :=
  have : IsSimpleModule k k := isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self k)
  indecomposable_of_isSimpleModule _

/-- `ℤ/p` is a simple `ℤ`-module for `p` prime. -/
theorem isSimpleModule_zmod (p : ℕ) [hp : Fact p.Prime] : IsSimpleModule ℤ (ZMod p) where
  eq_bot_or_eq_top N := by
    have : Fact (Nat.card (ZMod p)).Prime := ⟨by rw [Nat.card_zmod]; exact hp.out⟩
    rcases AddSubgroup.eq_bot_or_eq_top_of_prime_card N.toAddSubgroup with h | h
    · exact Or.inl (Submodule.toAddSubgroup_injective (by simpa using h))
    · exact Or.inr (Submodule.toAddSubgroup_injective (by simpa using h))

/-- A field has finite representation type: `k` is its only indecomposable module.
Catalogue: rt-def-finite-representation-type. -/
theorem isRepresentationFinite_field (k : Type u) [Field k] : Algebra.IsRepresentationFinite k :=
  ⟨1, fun _ => ModuleCat.of k k, fun N _ hN => ⟨0, iso_of_indecomposable_field N hN⟩⟩

/-- `ℤ` has infinite representation type: the `ℤ/p`, `p` prime, are pairwise non-isomorphic
indecomposables. Catalogue: rt-def-finite-representation-type. -/
theorem not_isRepresentationFinite_int : ¬ Algebra.IsRepresentationFinite ℤ := by
  rintro ⟨n, M, hM⟩
  obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (∑ i, Nat.card (M i) + 1)
  have := Fact.mk hp
  have := isSimpleModule_zmod p
  obtain ⟨i, ⟨e⟩⟩ := hM (ModuleCat.of ℤ (ZMod p)) inferInstance
    (indecomposable_of_isSimpleModule _)
  have hc : Nat.card (M i) = p := by
    rw [← Nat.card_congr e.toLinearEquiv.toEquiv]; exact Nat.card_zmod p
  have hle : Nat.card (M i) ≤ ∑ j, Nat.card (M j) :=
    Finset.single_le_sum (f := fun j => Nat.card (M j)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)
  omega

/-- A field is not tame (it has finite representation type).
Catalogue: rt-def-tame-representation-type. -/
theorem not_isTame_field (k : Type u) [Field k] : ¬ Algebra.IsTame k k :=
  fun h => h.2.1 (isRepresentationFinite_field k)

/-- No algebra over the finite field `𝔽₂` is tame: the notion is Webb's, over infinite fields.
Catalogue: rt-def-tame-representation-type. -/
theorem not_isTame_zmod_two (A : Type) [Ring A] [Algebra (ZMod 2) A] :
    ¬ Algebra.IsTame (ZMod 2) A :=
  fun h => have := h.1; _root_.not_finite (ZMod 2)

/-- Over `k` itself, with no bimodules, the one exception `k` covers dimension `1`: the finitely
many exceptional modules of `IsParametrisedBy` are needed.
Catalogue: rt-def-tame-representation-type. -/
theorem isParametrisedBy_field_one (k : Type u) [Field k] :
    Algebra.IsParametrisedBy k (A := k) (m := 0) Fin.elim0 (fun i => Fin.elim0 i) 1 :=
  ⟨1, ![ModuleCat.of k k], fun M _ _ hM => Or.inl ⟨0, iso_of_indecomposable_field M hM⟩⟩

/-- A field is not domestic (not even tame).
Catalogue: rt-def-domestic-representation-type. -/
theorem not_isDomestic_field (k : Type u) [Field k] : ¬ Algebra.IsDomestic k k :=
  fun h => not_isTame_field k h.1

/-- No algebra over `𝔽₂` is domestic.
Catalogue: rt-def-domestic-representation-type. -/
theorem not_isDomestic_zmod_two (A : Type) [Ring A] [Algebra (ZMod 2) A] :
    ¬ Algebra.IsDomestic (ZMod 2) A :=
  fun h => not_isTame_zmod_two A h.1

/-- The `d`-independent clause of `IsDomestic` holds for `k`: the empty family of bimodules with
the exception `k` serves every dimension `d`.
Catalogue: rt-def-domestic-representation-type. -/
theorem exists_forall_isParametrisedBy_field (k : Type u) [Field k] :
    ∃ (m : ℕ) (r : Fin m → ℕ) (Φ : ∀ i, k →ₐ[k] Matrix (Fin (r i)) (Fin (r i)) k[X]),
      ∀ d, Algebra.IsParametrisedBy k r Φ d :=
  ⟨0, Fin.elim0, fun i => Fin.elim0 i, fun _ =>
    ⟨1, ![ModuleCat.of k k], fun M _ _ hM => Or.inl ⟨0, iso_of_indecomposable_field M hM⟩⟩⟩

/-- The one-dimensional `k⟨X, Y⟩`-module `k` on which `X` and `Y` act by `c`. -/
def oneDim {k : Type u} [Field k] (c : k) : ModuleCat.{u} (FreeAlgebra k (Fin 2)) :=
  @ModuleCat.of _ _ k _ (Module.compHom k (FreeAlgebra.lift k fun _ : Fin 2 => c).toRingHom)

/-- `oneDim c` is finite-dimensional over `k`. -/
theorem finiteDimensional_oneDim {k : Type u} [Field k] (c : k) : FiniteDimensional k (oneDim c) :=
  Module.Finite.of_surjective (LinearMap.toSpanSingleton k (oneDim c) (show oneDim c from (1 : k)))
    fun y => ⟨y, by
      change (FreeAlgebra.lift k fun _ : Fin 2 => c).toRingHom (algebraMap k _ y) * (1 : k) = y
      rw [mul_one]
      exact (FreeAlgebra.lift k fun _ : Fin 2 => c).commutes y⟩

/-- `oneDim c` is simple, hence indecomposable. -/
theorem indecomposable_oneDim {k : Type u} [Field k] (c : k) : Indecomposable (oneDim c) := by
  have : Nontrivial (oneDim c) := inferInstanceAs (Nontrivial k)
  have : IsSimpleModule (FreeAlgebra k (Fin 2)) (oneDim c) :=
    { eq_bot_or_eq_top := fun P => by
        by_cases hP : P = ⊥
        · exact Or.inl hP
        right
        obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hP
        refine eq_top_iff.2 fun y _ => ?_
        have hx0' : @id k x ≠ 0 := hx0
        have := P.smul_mem (algebraMap k (FreeAlgebra k (Fin 2)) (@id k y / @id k x)) hx
        convert this using 1
        change @id k y = (FreeAlgebra.lift k fun _ : Fin 2 => c)
          (algebraMap k _ (@id k y / @id k x)) * @id k x
        rw [AlgHom.commutes]
        exact (div_mul_cancel₀ _ hx0').symm }
  exact indecomposable_of_isSimpleModule _

/-- The zero algebra is not wild: `M ⊗ N = 0` is never indecomposable.
Catalogue: rt-def-wild-representation-type. -/
theorem not_isWild_punit (k : Type u) [Field k] : ¬ Algebra.IsWild k PUnit.{u + 1} := by
  rintro ⟨r, Φ, h⟩
  have hind := (h (oneDim (0 : k)) (oneDim (0 : k)) (finiteDimensional_oneDim (0 : k))
    (finiteDimensional_oneDim (0 : k)) (indecomposable_oneDim (0 : k))).1
  have : Subsingleton (ModuleCat.freeTensor Φ (oneDim (0 : k))) :=
    Module.subsingleton PUnit.{u + 1} _
  exact hind.1 (ModuleCat.isZero_of_subsingleton _)

/-- The `k`-action on `k^r ⊗ oneDim t` for an algebra map `Φ : k → Mᵣ(k⟨X,Y⟩)`. -/
theorem smul_freeTensor_oneDim {k : Type u} [Field k] {r : ℕ}
    (Φ : k →ₐ[k] Matrix (Fin r) (Fin r) (FreeAlgebra k (Fin 2))) (t c : k)
    (v : ModuleCat.freeTensor Φ (oneDim t)) :
    (c • v : ModuleCat.freeTensor Φ (oneDim t)) = show Fin r → k from fun i => c * @id k (v i) := by
  change (fun i => ∑ j, (FreeAlgebra.lift k fun _ : Fin 2 => t).toRingHom (Φ c i j) *
    @id k (v j)) = _
  have hΦ : Φ c = algebraMap k _ c := by simpa using Φ.commutes c
  funext i
  rw [hΦ, Finset.sum_eq_single i]
  · simp [Matrix.algebraMap_matrix_apply]
  · intro j _ hji
    simp [Matrix.algebraMap_matrix_apply, Ne.symm hji]
  · simp

/-- A field is not wild: `M ⊗ -` identifies the non-isomorphic modules `X, Y ↦ 0` and `X, Y ↦ 1`.
Catalogue: rt-def-wild-representation-type. -/
theorem not_isWild_field (k : Type u) [Field k] : ¬ Algebra.IsWild k k := by
  rintro ⟨r, Φ, h⟩
  have hiso := (h (oneDim (0 : k)) (oneDim (1 : k)) (finiteDimensional_oneDim (0 : k))
    (finiteDimensional_oneDim (1 : k)) (indecomposable_oneDim (0 : k))).2
    (indecomposable_oneDim (1 : k))
  let e : ModuleCat.freeTensor Φ (oneDim (0 : k)) ≃ₗ[k] ModuleCat.freeTensor Φ (oneDim (1 : k)) :=
    { toFun := fun v => (v : Fin r → k)
      invFun := fun v => (v : Fin r → k)
      map_add' := fun _ _ => rfl
      map_smul' := fun c v => by
        rw [RingHom.id_apply]
        exact (smul_freeTensor_oneDim Φ 0 c v).trans (smul_freeTensor_oneDim Φ 1 c v).symm
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨f⟩ := hiso ⟨e.toModuleIso⟩
  have hX := f.toLinearEquiv.map_smul (FreeAlgebra.ι k (0 : Fin 2))
    (show oneDim (0 : k) from (1 : k))
  have h0 : FreeAlgebra.ι k (0 : Fin 2) • (show oneDim (0 : k) from (1 : k)) = 0 := by
    change (FreeAlgebra.lift k fun _ : Fin 2 => (0 : k)).toRingHom (FreeAlgebra.ι k 0) * 1 = 0
    simp
  have h1 : ∀ y : oneDim (1 : k), FreeAlgebra.ι k (0 : Fin 2) • y = y := fun y => by
    change (FreeAlgebra.lift k fun _ : Fin 2 => (1 : k)).toRingHom (FreeAlgebra.ι k 0) * @id k y =
      @id k y
    simp
  rw [h0, h1, map_zero] at hX
  exact (one_ne_zero : (1 : k) ≠ 0) (f.toLinearEquiv.injective (hX.symm.trans (map_zero _).symm))

/-- A field is a Nakayama algebra: its indecomposable modules are one-dimensional.
Catalogue: rt-def-nakayama-algebra. -/
theorem isNakayama_field (k : Type u) [Field k] : Algebra.IsNakayama k := by
  intro P _ hP _ N₁ N₂
  obtain ⟨e⟩ := iso_of_indecomposable_field P hP
  have : IsSimpleModule k k := isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self k)
  have : IsSimpleModule k P := IsSimpleModule.congr e.toLinearEquiv
  rcases eq_bot_or_eq_top N₁ with h | h
  · exact Or.inl (h ▸ bot_le)
  · exact Or.inr (h ▸ le_top)

/-- The zero ring is a Nakayama algebra: it has no indecomposable modules.
Catalogue: rt-def-nakayama-algebra. -/
theorem isNakayama_punit : Algebra.IsNakayama PUnit.{u + 1} := by
  intro P _ hP
  have : Subsingleton P := Module.subsingleton PUnit.{u + 1} _
  exact absurd (ModuleCat.isZero_of_subsingleton P) hP.1

/-- Over a commutative domain `R`, the `R`-module `R` is indecomposable. -/
theorem indecomposable_self_of_isDomain (R : Type u) [CommRing R] [IsDomain R] :
    Indecomposable (ModuleCat.of R R) := by
  refine ⟨fun h => one_ne_zero ((ModuleCat.isZero_iff_subsingleton.1 h).elim (1 : R) 0),
    fun Y Z e => ?_⟩
  by_contra hYZ
  rw [not_or, ModuleCat.isZero_iff_subsingleton, ModuleCat.isZero_iff_subsingleton,
    not_subsingleton_iff_nontrivial, not_subsingleton_iff_nontrivial] at hYZ
  obtain ⟨hY, hZ⟩ := hYZ
  obtain ⟨y, hy⟩ := exists_ne (0 : Y)
  obtain ⟨z, hz⟩ := exists_ne (0 : Z)
  let e' : R ≃ₗ[R] Y × Z := (e ≪≫ biprodIsoProd Y Z).toLinearEquiv
  have h1 : ∀ c : R, e' (c * e'.symm (y, 0)) = (c • y, 0) := fun c => by
    rw [← smul_eq_mul, map_smul, e'.apply_symm_apply, Prod.smul_mk, smul_zero]
  have h2 : ∀ c : R, e' (c * e'.symm (0, z)) = (0, c • z) := fun c => by
    rw [← smul_eq_mul, map_smul, e'.apply_symm_apply, Prod.smul_mk, smul_zero]
  have hab := h1 (e'.symm (0, z))
  rw [mul_comm, h2, Prod.mk.injEq] at hab
  have h0 : e'.symm (0, z) * e'.symm (y, 0) = 0 :=
    e'.injective (by rw [h1, ← hab.1, map_zero]; rfl)
  rcases mul_eq_zero.1 h0 with h | h
  · exact hz (congrArg Prod.snd ((e'.symm.map_eq_zero_iff).1 h))
  · exact hy (congrArg Prod.fst ((e'.symm.map_eq_zero_iff).1 h))

/-- `ℤ` is not a Nakayama algebra: the indecomposable projective `ℤ` has the incomparable
submodules `2ℤ` and `3ℤ`. Catalogue: rt-def-nakayama-algebra. -/
theorem not_isNakayama_int : ¬ Algebra.IsNakayama ℤ := by
  intro h
  rcases h _ (Module.Finite.self ℤ) (indecomposable_self_of_isDomain ℤ)
    (Or.inl inferInstance) (Submodule.span ℤ {(2 : ℤ)}) (Submodule.span ℤ {(3 : ℤ)}) with h | h
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self 2))
    have ha' : a * 3 = 2 := ha
    omega
  · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h (Submodule.mem_span_singleton_self 3))
    have ha' : a * 2 = 3 := ha
    omega

/-- The Auslander–Reiten quiver of a field has exactly one vertex, `[k]`.
Catalogue: rt-con-auslander-reiten-quiver. -/
theorem auslanderReitenQuiver_field_unique (k : Type u) [Field k] :
    Nonempty (AuslanderReitenQuiver k k) ∧ Subsingleton (AuslanderReitenQuiver k k) := by
  refine ⟨⟨Quotient.mk _ ⟨ModuleCat.of k k, Module.Finite.self k, indecomposable_self k⟩⟩,
    ⟨fun x y => Quotient.inductionOn₂ x y fun M N => Quotient.sound ?_⟩⟩
  obtain ⟨eM⟩ := iso_of_indecomposable_field M.1 M.2.2
  obtain ⟨eN⟩ := iso_of_indecomposable_field N.1 N.2.2
  exact ⟨eM ≪≫ eN.symm⟩

/-- `0 → 0 → M → M → 0` is not almost split: `0` is not indecomposable.
Catalogue: rt-con-auslander-reiten-quiver. -/
theorem not_isAlmostSplit_zero_left {A : Type u} [Ring A] (M : ModuleCat.{u} A) :
    ¬ (ShortComplex.mk (0 : ModuleCat.of A PUnit.{u + 1} ⟶ M) (𝟙 M) (by simp)).IsAlmostSplit :=
  fun h => h.2.2.1.1 (ModuleCat.isZero_of_subsingleton _)

/-- The split sequence `0 → k → k ⊞ k → k → 0` is not almost split.
Catalogue: rt-con-auslander-reiten-quiver. -/
theorem not_isAlmostSplit_split (k : Type u) [Field k] :
    ¬ (ShortComplex.mk (biprod.inl : ModuleCat.of k k ⟶ ModuleCat.of k k ⊞ ModuleCat.of k k)
      biprod.snd (by simp)).IsAlmostSplit :=
  fun h => h.2.2.2.2.1 inferInstance

/-- If `x` is nilpotent and `x² v ≠ 0`, multiplication by `x` is radical and its square is a
nonzero element of `rad²(M, M)`. -/
theorem radicalSq_ne_bot_of_isNilpotent (k : Type u) [Field k] {A : Type u} [CommRing A]
    [Algebra k A] (M : ModuleCat.{u} A) [Module.Finite A M] (x : A) (hx : IsNilpotent x)
    (v : M) (hv : x • x • v ≠ 0) : radicalSq k M M ≠ ⊥ := by
  let f : End M := ModuleCat.ofHom (LinearMap.lsmul A M x)
  have hpow : ∀ n : ℕ, f ^ n = ModuleCat.ofHom (LinearMap.lsmul A M (x ^ n)) := by
    intro n
    induction n with
    | zero =>
      refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      change a = (x ^ 0) • a; rw [pow_zero, one_smul]
    | succ n ih =>
      rw [pow_succ, End.mul_def, ih]
      refine ModuleCat.hom_ext (LinearMap.ext fun a => ?_)
      change x ^ n • x • a = x ^ (n + 1) • a; rw [pow_succ, mul_smul]
  have hfn : IsNilpotent f := by
    obtain ⟨n, hn⟩ := hx
    refine ⟨n, ?_⟩
    rw [hpow, hn]
    exact ModuleCat.hom_ext (LinearMap.ext fun a => zero_smul A a)
  have hf : f ∈ radical k M M := Submodule.subset_span fun g => by
    let G : End M := g
    have hc : Commute G f := ModuleCat.hom_ext (LinearMap.ext fun a => by
      change g.hom (x • a) = x • g.hom a; exact map_smul g.hom x a)
    exact (isUnit_iff_isIso (1 - G * f)).1 (hc.isNilpotent_mul_left hfn).isUnit_one_sub
  have hff : f ≫ f ∈ radicalSq k M M :=
    Submodule.subset_span ⟨M, inferInstance, f, f, hf, hf, rfl⟩
  intro hbot
  rw [hbot, Submodule.mem_bot] at hff
  exact hv (congrArg (fun φ : M ⟶ M => φ.hom v) hff)

/-- Over `A = k[X]/(X³)`, `rad²(A, A) ≠ 0`: multiplication by `X` is radical and its square,
multiplication by `X² ≠ 0`, lies in `rad²`. Catalogue: rt-con-auslander-reiten-quiver. -/
theorem radicalSq_ne_bot_truncPoly (k : Type u) [Field k] :
    radicalSq k (ModuleCat.of (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3})
      (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}))
      (ModuleCat.of (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}) (k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}))
      ≠ ⊥ := by
  refine radicalSq_ne_bot_of_isNilpotent k _ (Ideal.Quotient.mk _ X)
    ⟨3, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.mem_span_singleton_self _⟩
    (1 : k[X] ⧸ Ideal.span {(X : k[X]) ^ 3}) ?_
  change Ideal.Quotient.mk _ X * (Ideal.Quotient.mk _ X * 1) ≠ 0
  rw [mul_one, ← map_mul, Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    Polynomial.X_pow_dvd_iff]
  intro h
  simpa using h 2 (by norm_num)

/-- `dim kG = 4` for `G = C₂ × C₂`.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem finrank_monoidAlgebra_klein (k : Type u) [Field k] :
    Module.finrank k (MonoidAlgebra k (Multiplicative (ZMod 2 × ZMod 2))) = 4 := by
  rw [Module.finrank_eq_card_basis (MonoidAlgebra.basis _ k), Fintype.card_multiplicative,
    Fintype.card_prod, ZMod.card]

variable (k : Type u) [Field k] (p : ℕ) [CharP k p]

/-- `(i, j)` sends `(u, v)` to `(u, v + i α u + j β u)`. -/
theorem ofTopSocle_apply {T S : Type u} [AddCommGroup T] [Module k T] [AddCommGroup S]
    [Module k S] (α β : T →ₗ[k] S) (g : Multiplicative (ZMod p × ZMod p)) (x : T × S) :
    Representation.ofTopSocle k p α β g x = (x.1, x.2 +
      (ZMod.castHom (dvd_refl p) k (Multiplicative.toAdd g).1 • α x.1 +
        ZMod.castHom (dvd_refl p) k (Multiplicative.toAdd g).2 • β x.1)) :=
  Prod.ext (by simp [Representation.ofTopSocle]) (by simp [Representation.ofTopSocle])

/-- `dim M_{2n+1} = 2n + 1`. Catalogue: rt-con-string-modules-m-2n-1-k-cp-cp. -/
theorem finrank_stringModule (n : ℕ) :
    Module.finrank k ((Fin n →₀ k) × (Fin (n + 1) →₀ k)) = 2 * n + 1 := by
  simp [Module.finrank_prod, Module.finrank_finsupp_self]; ring

/-- `M₁` is the trivial module. Catalogue: rt-con-string-modules-m-2n-1-k-cp-cp. -/
theorem stringModule_zero (g : Multiplicative (ZMod p × ZMod p)) :
    Representation.stringModule k p 0 g = 1 := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨u, v⟩ := x
  obtain rfl : u = 0 := Subsingleton.elim _ _
  rw [Representation.stringModule, ofTopSocle_apply]
  simp

/-- `a u₁ = u₁ + v₀` in `M_{2n+3}`. Catalogue: rt-con-string-modules-m-2n-1-k-cp-cp. -/
theorem stringModule_a_u₁ (n : ℕ) :
    Representation.stringModule k p (n + 1) (Multiplicative.ofAdd (1, 0)) (Finsupp.single 0 1, 0)
      = (Finsupp.single 0 1, Finsupp.single 0 1) := by
  rw [Representation.stringModule, ofTopSocle_apply]
  simp only [toAdd_ofAdd, map_one, map_zero, one_smul, zero_smul, add_zero, zero_add,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Fin.castSucc_zero]

/-- `dim W_{2n+1} = 2n + 1`.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem finrank_stringModuleW (n : ℕ) :
    Module.finrank k ((Fin (n + 1) →₀ k) × (Fin n →₀ k)) = 2 * n + 1 := by
  simp [Module.finrank_prod, Module.finrank_finsupp_self]; ring

/-- `W₁` is the trivial module.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem stringModuleW_zero (g : Multiplicative (ZMod p × ZMod p)) :
    Representation.stringModuleW k p 0 g = 1 := by
  refine LinearMap.ext fun x => Prod.ext ?_ (Subsingleton.elim _ _)
  rw [Representation.stringModuleW, ofTopSocle_apply]
  rfl

/-- `a u₀ = u₀` in `W_{2n+3}`: the end `u₀` of the string is killed by `a - 1`.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem stringModuleW_a_u₀ (n : ℕ) :
    Representation.stringModuleW k p (n + 1) (Multiplicative.ofAdd (1, 0)) (Finsupp.single 0 1, 0)
      = (Finsupp.single 0 1, 0) := by
  rw [Representation.stringModuleW, ofTopSocle_apply]
  refine Prod.ext rfl (Finsupp.ext fun j => ?_)
  simp only [toAdd_ofAdd, map_one, map_zero, one_smul, zero_smul, add_zero, zero_add]
  change (Finsupp.single (0 : Fin (n + 2)) (1 : k)) j.succ = 0
  exact Finsupp.single_eq_of_ne (Fin.succ_ne_zero j)

/-- `dim E_{f,n} = 2 n deg f`.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem finrank_bandModule (f : k[X]) (hf : f ≠ 0) (n : ℕ) :
    Module.finrank k ((k[X] ⧸ Ideal.span {f ^ n}) × (k[X] ⧸ Ideal.span {f ^ n}))
      = 2 * (n * f.natDegree) := by
  have : Module.Finite k (k[X] ⧸ Ideal.span {f ^ n}) :=
    (AdjoinRoot.powerBasis (pow_ne_zero n hf)).finite
  rw [Module.finrank_prod, finrank_quotient_span_eq_natDegree, natDegree_pow]; ring

/-- `b` acts trivially on `E_{0,1}` (`b - 1 = X = 0` on `k[X]/(X)`).
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem bandModule_X_one_b :
    Representation.bandModule k p X 1 (Multiplicative.ofAdd (0, 1)) = 1 := by
  have hX : Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 1}) X = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  refine LinearMap.ext fun x => ?_
  rw [Representation.bandModule, ofTopSocle_apply]
  simp [hX]

/-- `a` acts trivially on `E_{∞,1}`, which is not `E_{0,1}`: there `a - 1 = id`.
Catalogue: rt-con-diagrammatic-list-indecomposable-k-c2-x-c2-modules-character. -/
theorem bandModuleInfty_one_a :
    Representation.bandModuleInfty k p 1 (Multiplicative.ofAdd (1, 0)) = 1 := by
  have hX : Ideal.Quotient.mk (Ideal.span {(X : k[X]) ^ 1}) X = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
  refine LinearMap.ext fun x => ?_
  rw [Representation.bandModuleInfty, ofTopSocle_apply]
  simp [hX]

/-- The trivial module `k = M₁` is a string module. Catalogue: rt-def-string-module. -/
theorem isStringModule_trivial :
    (Representation.trivial k (Multiplicative (ZMod p × ZMod p)) k).IsStringModule := by
  refine Or.inl ⟨0, Or.inl ⟨Representation.Equiv.mk
    ((Finsupp.uniqueLinearEquiv k k (0 : Fin 1)).symm.trans LinearEquiv.uniqueProd.symm)
    fun g => ?_⟩⟩
  rw [stringModule_zero]
  exact LinearMap.ext fun _ => rfl

/-- A string module `M_{2n+1}` (odd dimension) is not a band module.
Catalogue: rt-def-band-module. -/
theorem not_isBandModule_stringModule (n : ℕ) :
    ¬ (Representation.stringModule k p n).IsBandModule := by
  rintro ⟨f, m, hf, -, -, ⟨e⟩⟩
  have := e.toLinearEquiv.finrank_eq
  rw [finrank_bandModule k f hf.ne_zero, finrank_stringModule] at this
  omega

/-- The zero module is not a band module (`n ≥ 1`, `f` irreducible give dimension `≥ 2`).
Catalogue: rt-def-band-module. -/
theorem not_isBandModule_zero :
    ¬ (Representation.trivial k (Multiplicative (ZMod p × ZMod p)) PUnit.{u + 1}).IsBandModule := by
  rintro ⟨f, m, hf, -, hm, ⟨e⟩⟩
  have := e.toLinearEquiv.finrank_eq
  rw [finrank_bandModule k f hf.ne_zero, Module.finrank_zero_of_subsingleton] at this
  have := hf.natDegree_pos
  have : 0 < m * f.natDegree := Nat.mul_pos hm this
  omega

/-- The Auslander–Reiten quiver of an algebraically closed field `k` has no arrows:
`rad(k, k) = 0`. Arrows are counted only over an algebraically closed `k` and a
finite-dimensional `A`, so the statement is made over such a `k`.
Catalogue: rt-con-auslander-reiten-quiver. -/
theorem auslanderReitenQuiver_isAlgClosed_isEmpty_hom (k : Type u) [Field k] [IsAlgClosed k]
    (x y : AuslanderReitenQuiver k k) : IsEmpty (x ⟶ y) := by
  have hsimple : ∀ M : {M : ModuleCat.{u} k // Module.Finite k M ∧ Indecomposable M}, Simple M.1 :=
    fun M => by
      obtain ⟨e⟩ := iso_of_indecomposable_field M.1 M.2.2
      have : IsSimpleModule k k := isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self k)
      exact (simple_iff_isSimpleModule' _).2 (IsSimpleModule.congr e.toLinearEquiv)
  have := hsimple x.out
  have := hsimple y.out
  have hrad : radical k x.out.1 y.out.1 = ⊥ := by
    refine (Submodule.span_eq_bot).2 fun f hf => ?_
    by_contra hf0
    have := isIso_of_hom_simple hf0
    have := hf (inv f)
    rw [IsIso.hom_inv_id, sub_self] at this
    exact (indecomposable_of_simple x.out.1).1 ((IsZero.iff_id_eq_zero _).2
      (by rw [← IsIso.hom_inv_id (0 : x.out.1 ⟶ x.out.1), Limits.zero_comp]))
  change IsEmpty (Fin _)
  rw [hrad]
  simp [Module.finrank_zero_of_subsingleton]
  infer_instance

end RepresentationTypeSanity

namespace ComplementaryLemmas.RepresentationType

open Representation

variable (k : Type u) [Field k] (p : ℕ) [CharP k p]

/-- The two-dimensional module with a single arrow, `a - 1` from `u` to `v`, is a string module.
Catalogue: rt-def-string-module. -/
theorem isStringModule_arrow_a : (ofTopSocle k p (.id : k →ₗ[k] k) 0).IsStringModule := by
  rw [isStringModule_iff_exists_isOpenZigzag]
  obtain ⟨x, hx⟩ := exists_isOpenZigzag_ofTopSocle (p := p) (α := .id) (β := 0)
    (Module.Basis.singleton (Fin 1) k) (Module.Basis.singleton (Fin 1) k) 1 (by omega)
    (fun j => by rw [Nat.cast_one, add_sub_cancel_right, member_natCast]; rfl)
    fun j => by rw [member_eq_zero _ (by omega), LinearMap.zero_apply]
  exact ⟨_, _, x, by omega, hx⟩

/-- The two-dimensional module with a single arrow, `b - 1` from `u` to `v`, is a string module.
Catalogue: rt-def-string-module. -/
theorem isStringModule_arrow_b : (ofTopSocle k p (0 : k →ₗ[k] k) .id).IsStringModule := by
  rw [isStringModule_iff_exists_isOpenZigzag]
  obtain ⟨x, hx⟩ := exists_isOpenZigzag_ofTopSocle (p := p) (α := 0) (β := .id)
    (Module.Basis.singleton (Fin 1) k) (Module.Basis.singleton (Fin 1) k) 0 (by omega)
    (fun j => by rw [member_eq_zero _ (by omega), LinearMap.zero_apply])
    fun j => by rw [Nat.cast_zero, add_zero, member_natCast]; rfl
  exact ⟨_, _, x, by omega, hx⟩

/-- The module with the single arrow `a - 1` is not a band module: the operator that would close the
band is `0`. Catalogue: rt-def-band-module. -/
theorem not_isBandModule_arrow_a : ¬ (ofTopSocle k p (.id : k →ₗ[k] k) 0).IsBandModule :=
  not_isBandModule_of_isStringModule (isStringModule_arrow_a k p)

/-- The module with the single arrow `b - 1` is not a band module.
Catalogue: rt-def-band-module. -/
theorem not_isBandModule_arrow_b : ¬ (ofTopSocle k p (0 : k →ₗ[k] k) .id).IsBandModule :=
  not_isBandModule_of_isStringModule (isStringModule_arrow_b k p)

/-- If `c ≠ 0`, the two arrows `(a - 1) u = v` and `(b - 1) u = c v` form a band.
Catalogue: rt-def-band-module. -/
theorem isBandModule_two_arrows {c : k} (hc : c ≠ 0) :
    (ofTopSocle k p (.id : k →ₗ[k] k) (c • .id)).IsBandModule := by
  let φ := LinearEquiv.smulOfNeZero k k c hc
  have : IsSimpleModule k k := isSimpleModule_iff_finrank_eq_one.2 (Module.finrank_self k)
  have : IsSimpleModule k (Module.AEval' φ.toLinearMap) :=
    IsSimpleModule.congr (Module.AEval'.of φ.toLinearMap).symm
  refine (isBandModule_iff_exists_linearEquiv _).2 ⟨k, _, _, φ, inferInstance, indecomposable_iff.2
    ⟨(Module.AEval'.of φ.toLinearMap).symm.toEquiv.nontrivial, fun P Q hPQ => ?_⟩, ⟨.refl _⟩⟩
  rcases eq_bot_or_eq_top (P.restrictScalars k) with h | h
  · exact Or.inl ((Submodule.restrictScalars_eq_bot_iff ..).1 h)
  · rw [Submodule.restrictScalars_eq_top_iff] at h
    exact Or.inr (by simpa [h] using hPQ.inf_eq_bot)

/-- The module with the two arrows `(a - 1) u = v` and `(b - 1) u = c v`, `c ≠ 0`, is not a string
module. Catalogue: rt-def-string-module. -/
theorem not_isStringModule_two_arrows {c : k} (hc : c ≠ 0) :
    ¬ (ofTopSocle k p (.id : k →ₗ[k] k) (c • .id)).IsStringModule :=
  fun h => not_isBandModule_of_isStringModule h (isBandModule_two_arrows k p hc)

variable {k}

variable (k) in
/-- The group algebra of `C₂` as a module for `C₂ × C₂`, through a homomorphism `χ` to `C₂`: if `χ`
is onto, this is the permutation module on the cosets of its kernel. -/
abbrev cosetModule (χ : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2)) :
    Representation k (Multiplicative (ZMod 2 × ZMod 2))
      (MonoidAlgebra k (Multiplicative (ZMod 2))) :=
  (leftRegular k (Multiplicative (ZMod 2))).comp χ

/-- If `χ a` is the generator `g` of `C₂`, then with `u = 1` and `v = g - 1` the arrow `a - 1` leads
from `u` to `v`, and so does `b - 1` if `χ b = g`, while it is missing if `χ b = 1`. -/
theorem nonempty_equiv_cosetModule [CharP k 2]
    {χ : Multiplicative (ZMod 2 × ZMod 2) →* Multiplicative (ZMod 2)}
    (ha : χ (.ofAdd (1, 0)) = .ofAdd 1) {c : k}
    (hb : ZMod.castHom (dvd_refl 2) k (χ (.ofAdd (0, 1))).toAdd = c) :
    Nonempty ((cosetModule k χ).Equiv (ofTopSocle k 2 (.id : k →ₗ[k] k) (c • .id))) := by
  let g : Multiplicative (ZMod 2) := .ofAdd 1
  have hg : ∀ x : Multiplicative (ZMod 2), x = 1 ∨ x = g := by decide
  have hg' : g⁻¹ = g := by decide
  let e : MonoidAlgebra k (Multiplicative (ZMod 2)) ≃ₗ[k] k × k :=
    { toFun := fun f => (f.coeff 1 + f.coeff g, f.coeff g)
      map_add' := fun f f' => by ext <;> simp; ring
      map_smul' := fun c f => by ext <;> simp [mul_add]
      invFun := fun z => .single 1 (z.1 - z.2) + .single g z.2
      left_inv := fun f => by
        ext x
        rcases hg x with rfl | rfl <;> simp [g]
      right_inv := fun z => by ext <;> simp [g] }
  have key : ∀ (y : Multiplicative (ZMod 2)) f, e (leftRegular k (Multiplicative (ZMod 2)) y f) =
      e f + (0, ZMod.castHom (dvd_refl 2) k y.toAdd * (e f).1) := fun y f => by
    rcases hg y with rfl | rfl
    · simp
    · have h1 : (leftRegular k (Multiplicative (ZMod 2)) g f).coeff 1 = f.coeff g := by
        rw [coeff_ofMulAction, smul_eq_mul, mul_one, hg']
      have h2 : (leftRegular k (Multiplicative (ZMod 2)) g f).coeff g = f.coeff 1 := by
        rw [coeff_ofMulAction, smul_eq_mul, inv_mul_cancel]
      have h3 : ZMod.castHom (dvd_refl 2) k g.toAdd = 1 := map_one (ZMod.castHom (dvd_refl 2) k)
      rw [h3, one_mul]
      refine Prod.ext ?_ ?_
      · change _ + _ = f.coeff 1 + f.coeff g + 0
        rw [h1, h2, add_zero, add_comm]
      · change _ = f.coeff g + (f.coeff 1 + f.coeff g)
        rw [add_left_comm, CharTwo.add_self_eq_zero, add_zero]
        exact h2
  exact nonempty_equiv_of_generators e
    (fun f => by
      rw [(ofTopSocle_a_b _ _ _).1]
      exact (key _ f).trans (by rw [ha, toAdd_ofAdd, map_one, one_mul]; rfl))
    fun f => by
      rw [(ofTopSocle_a_b _ _ _).2]
      exact (key _ f).trans (by rw [hb]; rfl)

/-- For `G = C₂ × C₂`, the permutation module `k[G/⟨b⟩]` is a string module, `E_{0,1}`.
Catalogue: rt-def-string-module. -/
theorem isStringModule_cosetModule_fst [CharP k 2] :
    (cosetModule k (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative).IsStringModule := by
  obtain ⟨e⟩ := nonempty_equiv_cosetModule (k := k) (c := 0)
    (χ := (AddMonoidHom.fst (ZMod 2) (ZMod 2)).toMultiplicative) rfl (map_zero _)
  rw [zero_smul] at e
  obtain ⟨l, r, x, hlr, hx⟩ :=
    (isStringModule_iff_exists_isOpenZigzag _).1 (isStringModule_arrow_a k 2)
  obtain ⟨y, hy⟩ := hx.of_equiv e
  exact (isStringModule_iff_exists_isOpenZigzag _).2 ⟨l, r, y, hlr, hy⟩

/-- For `G = C₂ × C₂`, the permutation module `k[G/⟨ab⟩]` is a band module, `E_{X-1,1}`.
Catalogue: rt-def-band-module. -/
theorem isBandModule_cosetModule_add [CharP k 2] :
    (cosetModule k (AddMonoidHom.fst (ZMod 2) (ZMod 2) +
      AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative).IsBandModule := by
  obtain ⟨e⟩ := nonempty_equiv_cosetModule (k := k) (c := 1)
    (χ := (AddMonoidHom.fst (ZMod 2) (ZMod 2) +
      AddMonoidHom.snd (ZMod 2) (ZMod 2)).toMultiplicative) rfl (map_one _)
  obtain ⟨f, n, hf, hX, hn, ⟨e'⟩⟩ := isBandModule_two_arrows k 2 one_ne_zero
  exact ⟨f, n, hf, hX, hn, ⟨e.trans e'⟩⟩

end ComplementaryLemmas.RepresentationType
