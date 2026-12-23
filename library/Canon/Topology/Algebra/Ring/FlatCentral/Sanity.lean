import Canon.Lemmas.ComplementaryLemmas.PerfectModule.IsPerfect
import Canon.Lemmas.ComplementaryLemmas.PerfectModule.LaurentFunctions
import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Tower
import Canon.Lemmas.ComplementaryLemmas.PerfectModule.Variables
import Canon.Topology.Algebra.Ring.FlatCentral
import Mathlib.Algebra.Category.ModuleCat.EpiMono
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Order
import Mathlib.NumberTheory.Padics.PadicIntegers
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Topology.Instances.ZMod
import Mathlib.Algebra.MvPolynomial.Basic

open CategoryTheory TensorProduct Opposite

universe u v w u₁ v₁

namespace FlatCentralSanity

/-- For `n ≠ 0` the module `ℤ ⧸ n` over `ℤ` is perfect: `0 → ℤ →(n·) ℤ → ℤ ⧸ n → 0`. -/
theorem isPerfect_int_quotient (n : ℤ) (hn : n ≠ 0) :
    (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {n})).IsPerfect := by
  refine ModuleCat.IsPerfect.of_exact (K := ModuleCat.of ℤ ℤ) (P := ModuleCat.of ℤ ℤ)
    (ModuleCat.ofHom (LinearMap.mulLeft ℤ n))
    (ModuleCat.ofHom (Submodule.mkQ (Ideal.span {n}))) ?_ ?_ ?_ (.of_projective _)
  · exact fun a b h => mul_left_cancel₀ hn h
  · exact Submodule.mkQ_surjective _
  · intro y
    simp only [ModuleCat.hom_ofHom, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton, Set.mem_range, LinearMap.mulLeft_apply]
    exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩

/-- A perfect module is finitely presented. -/
theorem finitePresentation_of_isPerfect {R : Type u} [Ring R] {M : ModuleCat.{v} R}
    (h : M.IsPerfect) : Module.FinitePresentation R M := by
  induction h with
  | of_projective M => exact Module.finitePresentation_of_projective R M
  | @of_exact K P M _ _ i f hi hf hex hK ih =>
    have := Module.finitePresentation_of_projective R P
    refine Module.finitePresentation_of_surjective f.hom hf ?_
    rw [LinearMap.exact_iff.mp hex, LinearMap.range_eq_map]
    exact (Module.Finite.fg_top (R := R)).map _

open Classical in
/-- Over a ring `R` with `ann(t) = tR`, a projective module `M` satisfies
`t • m = 0 → m ∈ t • M` (through a splitting of `R^(M) → M`). -/
theorem t_dvd_of_projective {R : Type u} [Ring R] (t : R)
    (hann : ∀ c : R, t * c = 0 → ∃ d, t * d = c) (M : Type v) [AddCommGroup M] [Module R M]
    [Module.Projective R M] (m : M) (hm : t • m = 0) : ∃ m' : M, t • m' = m := by
  let g : R → R := fun c => if h : t * c = 0 ∧ c ≠ 0 then (hann c h.1).choose else 0
  have hg0 : g 0 = 0 := by simp [g]
  have hg : ∀ c, t * c = 0 → t * g c = c := by
    intro c hc
    by_cases h0 : c = 0
    · subst h0; rw [hg0, mul_zero]
    · simp only [g, dif_pos (And.intro hc h0)]
      exact (hann c hc).choose_spec
  obtain ⟨s, hs⟩ := Module.projective_def.mp (inferInstance : Module.Projective R M)
  have hsm : t • s m = 0 := by rw [← map_smul, hm, map_zero]
  refine ⟨Finsupp.linearCombination R id ((s m).mapRange g hg0), ?_⟩
  rw [← map_smul]
  have : t • (s m).mapRange g hg0 = s m := by
    ext a
    have ha := congrArg (fun f : M →₀ R => f a) hsm
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.coe_zero, Pi.zero_apply] at ha
    simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
    exact hg _ ha
  rw [this]
  exact hs m

/-- Over a ring `R` with `t * t = 0` and `ann(t) = tR`, every perfect module `M` satisfies
`t • m = 0 → m ∈ t • M` (the property of `t_dvd_of_projective` survives the resolution step). -/
theorem t_dvd_of_isPerfect {R : Type u} [Ring R] (t : R) (ht : t * t = 0)
    (hann : ∀ c : R, t * c = 0 → ∃ d, t * d = c) {M : ModuleCat.{v} R} (h : M.IsPerfect) :
    ∀ m : M, t • m = 0 → ∃ m' : M, t • m' = m := by
  induction h with
  | of_projective M => exact t_dvd_of_projective t hann M
  | @of_exact K P M _ _ i f hi hf hex hK ih =>
    intro m hm
    obtain ⟨p, rfl⟩ := hf m
    have h2p : f.hom (t • p) = 0 := by rw [map_smul, hm]
    obtain ⟨k, hk⟩ := (hex (t • p)).mp h2p
    have h2k : t • k = 0 := by
      apply hi
      rw [map_smul, hk, smul_smul, ht, zero_smul, map_zero]
    obtain ⟨k', rfl⟩ := ih k h2k
    have h2 : t • (p - i.hom k') = 0 := by
      rw [smul_sub, sub_eq_zero, ← hk, map_smul]
    obtain ⟨p', hp'⟩ := t_dvd_of_projective t hann P _ h2
    have hfi : f.hom (i.hom k') = 0 := (hex _).mpr ⟨k', rfl⟩
    refine ⟨f.hom p', ?_⟩
    rw [← map_smul, hp', map_sub, hfi, sub_zero]

end FlatCentralSanity

namespace ComplementaryLemmas.FlatCentral

/-- The ideal `I` acts by zero on the quotient by `I`. -/
theorem smul_quotient_eq_zero {R : Type u} [CommRing R] {I : Ideal R} {z : R} (hz : z ∈ I)
    (m : R ⧸ I) : z • m = 0 := by
  rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 hz,
    zero_mul]

/-- Over `R ⧸ J`, where `J = 0`, a module has a finite resolution exactly when it has one over
`R`. -/
theorem resolved_tensor_iff {R : Type u} [CommRing R] {J : Ideal R} (hJ : J = ⊥) (M : Type u)
    [AddCommGroup M] [Module R M] : Resolved (R ⧸ J) ((R ⧸ J) ⊗[R] M) ↔ Resolved R M := by
  let e : (R ⧸ J) ≃ₗ[R] R := Submodule.quotEquivOfEqBot _ hJ
  let f : ((R ⧸ J) ⊗[R] M) ≃ₗ[R] M :=
    (TensorProduct.congr e (LinearEquiv.refl R M)).trans (TensorProduct.lid R M)
  constructor
  · intro h
    exact (Resolved.restrictScalars ((Resolved.of_projective R).of_equiv e.symm) h).of_equiv f
  · intro h
    let q : (R ⧸ J) ≃+* R := (Ideal.quotEquivOfEq hJ).trans (RingEquiv.quotientBot R)
    let _ : Module (R ⧸ J) R := Module.compHom R (q : (R ⧸ J) →+* R)
    have h1 : ∀ (x z : R), Ideal.Quotient.mk J x • z = x * z := fun x z => rfl
    have : IsScalarTower (R ⧸ J) R ((R ⧸ J) ⊗[R] M) := ⟨fun a z n => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [h1, mul_smul, ← Ideal.Quotient.algebraMap_eq, algebraMap_smul]⟩
    have : IsScalarTower (R ⧸ J) R R := ⟨fun a z n => by
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [h1, smul_eq_mul, smul_eq_mul, h1, mul_assoc]⟩
    refine Resolved.restrictScalars (B := R) ((Resolved.of_projective (R ⧸ J)).of_equiv ?_)
      (h.of_equiv f.symm)
    exact { q with map_smul' := fun a b => map_mul q a b }

section Presentation

variable {𝔷 : Type u} [CommRing 𝔷] [TopologicalSpace 𝔷] [IsTopologicalRing 𝔷] {ι : Type w}
  [Preorder ι] (P : ProDiscretePresentation 𝔷 ι) {I : Ideal 𝔷}

/-- Every open ideal contains an ideal of the presentation. -/
theorem exists_ideal_le (hI : IsOpen (I : Set 𝔷)) : ∃ i, P.ideal i ≤ I :=
  P.exists_subset I (hI.mem_nhds I.zero_mem)

/-- The quotient `𝔷 ⧸ I` is reasonable exactly when `I` is open and `I ⧸ J` is a finitely generated
ideal for every open ideal `J ≤ I`. So the choice of the presentation does not matter. -/
theorem isReasonable_iff_fg_map : P.IsReasonable I ↔ IsOpen (I : Set 𝔷) ∧
    ∀ J : Ideal 𝔷, IsOpen (J : Set 𝔷) → J ≤ I → (I.map (Ideal.Quotient.mk J)).FG := by
  refine and_congr_right fun _ => ⟨fun h J hJ hJI => ?_, fun h i hi =>
    (finitePresentation_tensor_quotient_iff hi).2 (h _ (P.isOpen i) hi)⟩
  obtain ⟨i, hi⟩ := exists_ideal_le P hJ
  have h1 := Ideal.FG.map ((finitePresentation_tensor_quotient_iff (hi.trans hJI)).1
    (h i (hi.trans hJI))) (Ideal.Quotient.factor hi)
  rwa [Ideal.map_map, Ideal.Quotient.factor_comp_mk] at h1

/-- For a presentation as in the source the image of `Iᵢ` in every `Zⱼ` is finitely generated. -/
theorem fg_map_ideal (hP : HasPerfectKernels P) (i j : ι) :
    ((P.ideal i).map (Ideal.Quotient.mk (P.ideal j))).FG := by
  have := P.directed
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  have := ((isPerfect_iff_resolved _).1 (hP i k hik)).finitePresentation
  have h1 : ((P.ideal i).map (Ideal.Quotient.mk (P.ideal k))).FG :=
    Module.Finite.iff_fg.1 (inferInstanceAs (Module.Finite (𝔷 ⧸ P.ideal k)
      (ModuleCat.of (𝔷 ⧸ P.ideal k) ((P.ideal i).map (Ideal.Quotient.mk (P.ideal k))))))
  have h2 := Ideal.FG.map h1 (Ideal.Quotient.factor (P.antitone hjk))
  rwa [Ideal.map_map, Ideal.Quotient.factor_comp_mk] at h2

/-- For a presentation as in the source it is enough to test a quotient over one `Zᵢ`. -/
theorem isReasonable_iff_exists (hP : HasPerfectKernels P) :
    P.IsReasonable I ↔ ∃ i, P.ideal i ≤ I ∧
      Module.FinitePresentation (𝔷 ⧸ P.ideal i) ((𝔷 ⧸ P.ideal i) ⊗[𝔷] (𝔷 ⧸ I)) := by
  have := P.directed
  rw [exists_finitePresentation_iff_forall P.ideal
    (fun i j => (exists_ge_ge i j).imp fun k h => ⟨P.antitone h.1, P.antitone h.2⟩)
    fun i j _ => fg_map_ideal P hP i j]
  exact and_congr_left fun _ => ⟨exists_ideal_le P, fun ⟨i, hi⟩ =>
    Submodule.isOpen_mono hi (P.isOpen i)⟩

/-- For a presentation as in the source, a quotient that is perfect over `Zᵢ` is perfect over every
later `Zⱼ`. -/
theorem isPerfect_of_le (hP : HasPerfectKernels P) {i j : ι} (hij : i ≤ j) (hi : P.ideal i ≤ I)
    (h : (ModuleCat.of (𝔷 ⧸ P.ideal i) ((𝔷 ⧸ P.ideal i) ⊗[𝔷] (𝔷 ⧸ I))).IsPerfect) :
    (ModuleCat.of (𝔷 ⧸ P.ideal j) ((𝔷 ⧸ P.ideal j) ⊗[𝔷] (𝔷 ⧸ I))).IsPerfect :=
  isPerfect_tensor_of_le (P.antitone hij) (fun _ hz m => smul_quotient_eq_zero (hi hz) m)
    (hP i j hij) h

/-- An admissible quotient is reasonable. -/
theorem isReasonable_of_isAdmissible (h : P.IsAdmissible I) : P.IsReasonable I := by
  obtain ⟨hP, i, hi, h⟩ := h
  exact (isReasonable_iff_exists P hP).2
    ⟨i, hi, ((isPerfect_iff_resolved _).1 h).finitePresentation⟩

/-- Two presentations as in the source have the same admissible quotients. -/
theorem isAdmissible_of_isAdmissible {ι' : Type*} [Preorder ι'] {P' : ProDiscretePresentation 𝔷 ι'}
    (hP' : HasPerfectKernels P') (h : P.IsAdmissible I) : P'.IsAdmissible I := by
  have := P.directed
  have := P'.directed
  obtain ⟨hP, i, hi, h⟩ := h
  obtain ⟨i', hi'⟩ := exists_ideal_le P' (P.isOpen i)
  obtain ⟨j₀, hj₀⟩ := exists_ideal_le P (P'.isOpen i')
  obtain ⟨j, hij, hj⟩ := exists_ge_ge i j₀
  obtain ⟨j₀', hj₀'⟩ := exists_ideal_le P' (P.isOpen j)
  obtain ⟨j', hij', hj'⟩ := exists_ge_ge i' j₀'
  have h1 : P.ideal j ≤ P'.ideal i' := (P.antitone hj).trans hj₀
  have h2 : P'.ideal j' ≤ P.ideal j := (P'.antitone hj').trans hj₀'
  have h3 := (isPerfect_iff_resolved _).1 (isPerfect_of_le P hP hij hi h)
  have h4 := (resolved_tensor_quotient_iff (h2.trans h1)).2
    ((isPerfect_iff_resolved _).1 (hP' i' j' hij'))
  have h5 := resolved_tensor_of_tower h2 h1
    (fun _ hz m => smul_quotient_eq_zero (hi'.trans hi hz) m) h4 h3
  exact ⟨hP', j', h2.trans (h1.trans (hi'.trans hi)), (isPerfect_iff_resolved _).2 h5⟩

/-- For a presentation as in the source every `Zᵢ` is admissible. -/
theorem isAdmissible_ideal (hP : HasPerfectKernels P) (i : ι) : P.IsAdmissible (P.ideal i) := by
  obtain ⟨e⟩ := nonempty_equiv_tensor (J := P.ideal i) (M := 𝔷 ⧸ P.ideal i)
  exact ⟨hP, i, le_rfl, (isPerfect_iff_resolved _).2 ((Resolved.of_projective _).of_equiv e)⟩

section Module

variable {M : Type v} [AddCommGroup M] [Module 𝔷 M]

/-- A finitely presented object may be tested over any reasonable quotient that kills it. -/
theorem isFinitelyPresentedModule_iff (hI : P.IsReasonable I) (hM : ∀ z ∈ I, ∀ m : M, z • m = 0) :
    P.IsFinitelyPresentedModule M ↔ Module.FinitePresentation (𝔷 ⧸ I) ((𝔷 ⧸ I) ⊗[𝔷] M) := by
  refine ⟨fun ⟨I', hI', hM', h⟩ => ?_, fun h => ⟨I, hI, hM, h⟩⟩
  rw [isReasonable_iff_fg_map] at hI hI'
  have hJ : IsOpen ((I ⊓ I' : Ideal 𝔷) : Set 𝔷) := hI.1.inter hI'.1
  exact (finitePresentation_tensor_iff inf_le_left hM (hI.2 _ hJ inf_le_left)).2
    ((finitePresentation_tensor_iff inf_le_right hM' (hI'.2 _ hJ inf_le_right)).1 h)

end Module

section Discrete

variable [DiscreteTopology 𝔷]

/-- Over a discrete ring the reasonable quotients are the finitely presented ones, whatever the
presentation. -/
theorem isReasonable_iff_fg : P.IsReasonable I ↔ I.FG := by
  rw [isReasonable_iff_fg_map, and_iff_right (isOpen_discrete _)]
  refine ⟨fun h => ?_, fun h J _ _ => h.map _⟩
  have h1 := (h ⊥ (isOpen_discrete _) bot_le).map
    (RingEquiv.quotientBot 𝔷 : 𝔷 ⧸ (⊥ : Ideal 𝔷) →+* 𝔷)
  rw [Ideal.map_map] at h1
  convert h1
  exact (Ideal.map_id I).symm

/-- Over a discrete ring the finitely presented objects are the finitely presented modules, whatever
the presentation. -/
theorem isFinitelyPresentedModule_iff_finitePresentation (M : Type v) [AddCommGroup M]
    [Module 𝔷 M] : P.IsFinitelyPresentedModule M ↔ Module.FinitePresentation 𝔷 M := by
  rw [isFinitelyPresentedModule_iff P ((isReasonable_iff_fg P).2 Submodule.fg_bot) fun z hz m => by
    rw [(Submodule.mem_bot _).1 hz, zero_smul]]
  let e : (𝔷 ⧸ (⊥ : Ideal 𝔷)) ≃ₗ[𝔷] 𝔷 := Submodule.quotEquivOfEqBot _ rfl
  refine ⟨fun h => ?_, fun h => inferInstance⟩
  have : Module.FinitePresentation 𝔷 (𝔷 ⧸ (⊥ : Ideal 𝔷)) := .of_equiv e.symm
  have := Module.FinitePresentation.trans 𝔷 ((𝔷 ⧸ (⊥ : Ideal 𝔷)) ⊗[𝔷] M) (𝔷 ⧸ (⊥ : Ideal 𝔷))
  exact Module.FinitePresentation.of_equiv ((TensorProduct.congr e (LinearEquiv.refl 𝔷 M)).trans
    (TensorProduct.lid 𝔷 M))

/-- Over a discrete ring the admissible quotients for a presentation as in the source are the
perfect ones, whatever this presentation. -/
theorem isAdmissible_iff_isPerfect (hP : HasPerfectKernels P) :
    P.IsAdmissible I ↔ (ModuleCat.of 𝔷 (𝔷 ⧸ I)).IsPerfect := by
  have := P.directed
  obtain ⟨j, hj⟩ := exists_ideal_le P (isOpen_discrete ((⊥ : Ideal 𝔷) : Set 𝔷))
  rw [isPerfect_iff_resolved]
  constructor
  · rintro ⟨-, i, hi, h⟩
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
    have h1 := (isPerfect_iff_resolved _).1 (isPerfect_of_le P hP hik hi h)
    exact (resolved_tensor_iff (le_bot_iff.1 ((P.antitone hjk).trans hj)) _).1 h1
  · exact fun h => ⟨hP, j, hj.trans bot_le, (isPerfect_iff_resolved _).2
      ((resolved_tensor_iff (le_bot_iff.1 hj) _).2 h)⟩

end Discrete

end Presentation

section Examples

/-- The presentation of a discrete ring by the two ideals `J` and `0`. -/
def twoStep {R : Type u} [CommRing R] [TopologicalSpace R] [DiscreteTopology R] (J : Ideal R) :
    ProDiscretePresentation R Bool where
  ideal b := bif b then ⊥ else J
  antitone := by
    rintro (_ | _) (_ | _) h
    exacts [le_rfl, bot_le, absurd h (by decide), le_rfl]
  directed := inferInstance
  isOpen _ := isOpen_discrete _
  exists_subset U hU := ⟨true, fun x hx => by
    rw [(Submodule.mem_bot R).1 hx]
    exact mem_of_mem_nhds hU⟩

/-- The presentation by `J` and `0` is as in the source when `R ⧸ J` is perfect over `R`. -/
theorem hasPerfectKernels_twoStep {R : Type u} [CommRing R] [TopologicalSpace R]
    [DiscreteTopology R] {J : Ideal R} (hJ : Resolved R (R ⧸ J)) :
    HasPerfectKernels (twoStep J) := by
  have h0 : ∀ b, Resolved (R ⧸ (twoStep J).ideal b)
      (((twoStep J).ideal b).map (Ideal.Quotient.mk ((twoStep J).ideal b))) := fun b => by
    obtain ⟨e⟩ := nonempty_equiv_tensor (J := (twoStep J).ideal b) (M := R ⧸ (twoStep J).ideal b)
    exact (resolved_tensor_quotient_iff le_rfl).1 ((Resolved.of_projective _).of_equiv e)
  rintro (_ | _) (_ | _) h
  · exact (isPerfect_iff_resolved _).2 (h0 false)
  · exact (isPerfect_iff_resolved _).2 ((resolved_tensor_quotient_iff (J := J) bot_le).1
      ((resolved_tensor_iff rfl _).2 hJ))
  · exact absurd h (by decide)
  · exact (isPerfect_iff_resolved _).2 (h0 true)

/-- Over the discrete ring `ℚ[X₀, X₁, …]`, presented by the ideals `(X₀, X₁, …)` and `0`, the
quotient by `(X₀, X₁, …)` is one of the `Zᵢ`, but it is neither reasonable nor admissible, and it is
no finitely presented object. -/
theorem not_isReasonable_idealOfVars [TopologicalSpace (MvPolynomial ℕ ℚ)]
    [DiscreteTopology (MvPolynomial ℕ ℚ)] :
    ¬ (twoStep (MvPolynomial.idealOfVars ℕ ℚ)).IsReasonable (MvPolynomial.idealOfVars ℕ ℚ) ∧
      ¬ (twoStep (MvPolynomial.idealOfVars ℕ ℚ)).IsAdmissible (MvPolynomial.idealOfVars ℕ ℚ) ∧
      ¬ (twoStep (MvPolynomial.idealOfVars ℕ ℚ)).IsFinitelyPresentedModule
        (MvPolynomial ℕ ℚ ⧸ MvPolynomial.idealOfVars ℕ ℚ) := by
  have h1 : ¬ (twoStep (MvPolynomial.idealOfVars ℕ ℚ)).IsReasonable
      (MvPolynomial.idealOfVars ℕ ℚ) :=
    fun h => not_fg_idealOfVars ℕ ℚ ((isReasonable_iff_fg _).1 h)
  refine ⟨h1, fun h => h1 (isReasonable_of_isAdmissible _ h), fun h => not_fg_idealOfVars ℕ ℚ ?_⟩
  have h2 := (isFinitelyPresentedModule_iff_finitePresentation _ _).1 h
  have h3 := Module.FinitePresentation.fg_ker (MvPolynomial.idealOfVars ℕ ℚ).mkQ
    (Submodule.mkQ_surjective _)
  rwa [Submodule.ker_mkQ] at h3

/-- A non-zero module killed by an element `t` with `t² = 0` and `ann(t) = tR` is not perfect. -/
theorem not_isPerfect_of_smul_eq_zero {R : Type u} [Ring R] {t : R} (ht : t * t = 0)
    (hann : ∀ c : R, t * c = 0 → ∃ d, t * d = c) {M : ModuleCat.{v} R} [Nontrivial M]
    (h0 : ∀ m : M, t • m = 0) : ¬ M.IsPerfect := fun h => by
  obtain ⟨m, hm⟩ := exists_ne (0 : M)
  obtain ⟨m', rfl⟩ := FlatCentralSanity.t_dvd_of_isPerfect t ht hann h m (h0 m)
  exact hm (h0 m')

/-- For a non-zero element `p` of a domain, no non-zero module killed by `p` is perfect over the
quotient by `p²`. -/
theorem not_isPerfect_quotient_sq {R : Type u} [CommRing R] [IsDomain R] {p : R} (hp : p ≠ 0)
    {M : ModuleCat.{v} (R ⧸ Ideal.span {p ^ 2})} [Nontrivial M]
    (h0 : ∀ m : M, Ideal.Quotient.mk (Ideal.span {p ^ 2}) p • m = 0) : ¬ M.IsPerfect := by
  refine not_isPerfect_of_smul_eq_zero ?_ (fun c hc => ?_) h0
  · rw [← map_mul, ← sq, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self _
  · obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, sq] at hc
    obtain ⟨d, rfl⟩ := (mul_dvd_mul_iff_left hp).1 hc
    exact ⟨Ideal.Quotient.mk _ d, (map_mul _ _ _).symm⟩

/-- Over `ℤ`, presented by `4ℤ` and `0`, the quotient `ℤ ⧸ 2` is admissible, as it is perfect over
`ℤ`; it is not perfect over `ℤ ⧸ 4`. So it would be wrong to ask for a quotient that is perfect over
every `Zᵢ`. -/
theorem isAdmissible_two_and_not_isPerfect :
    (twoStep (Ideal.span {(2 : ℤ) ^ 2})).IsAdmissible (Ideal.span {(2 : ℤ)}) ∧
      ¬ (ModuleCat.of (ℤ ⧸ Ideal.span {(2 : ℤ) ^ 2})
        ((ℤ ⧸ Ideal.span {(2 : ℤ) ^ 2}) ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)}))).IsPerfect := by
  have h1 : ∀ n : ℤ, n ≠ 0 → (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {n})).IsPerfect :=
    fun n hn => FlatCentralSanity.isPerfect_int_quotient n hn
  refine ⟨(isAdmissible_iff_isPerfect _ (hasPerfectKernels_twoStep
    ((isPerfect_iff_resolved _).1 (h1 _ (by decide))))).2 (h1 2 (by decide)), ?_⟩
  have h2 : Ideal.span {(2 : ℤ) ^ 2} ≤ Ideal.span {(2 : ℤ)} :=
    Ideal.span_singleton_le_span_singleton.2 (by decide)
  have hb := bijective_one_tmul (J := Ideal.span {(2 : ℤ) ^ 2}) (M := ℤ ⧸ Ideal.span {(2 : ℤ)})
    fun z hz m => smul_quotient_eq_zero (h2 hz) m
  have : Nontrivial (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [ne_eq, Ideal.span_singleton_eq_top]; decide)
  have : Nontrivial (ModuleCat.of (ℤ ⧸ Ideal.span {(2 : ℤ) ^ 2})
      ((ℤ ⧸ Ideal.span {(2 : ℤ) ^ 2}) ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)}))) := hb.injective.nontrivial
  refine not_isPerfect_quotient_sq two_ne_zero fun m => ?_
  obtain ⟨x, rfl⟩ := hb.surjective m
  change (2 : ℤ) • ((1 : ℤ ⧸ Ideal.span {(2 : ℤ) ^ 2}) ⊗ₜ[ℤ] x) = 0
  rw [← TensorProduct.tmul_smul, smul_quotient_eq_zero (Ideal.mem_span_singleton_self 2),
    TensorProduct.tmul_zero]

/-- The quotient `ℤ ⧸ 2` of the discrete ring `ℤ ⧸ 4` is reasonable, but not admissible. -/
theorem isReasonable_and_not_isAdmissible :
    (twoStep (⊥ : Ideal (ZMod 4))).IsReasonable (Ideal.span {2}) ∧
      ¬ (twoStep (⊥ : Ideal (ZMod 4))).IsAdmissible (Ideal.span {2}) := by
  refine ⟨(isReasonable_iff_fg _).2 (Submodule.fg_span_singleton _), fun h => ?_⟩
  have : Nontrivial (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [ne_eq, Ideal.span_singleton_eq_top]; decide)
  exact not_isPerfect_of_smul_eq_zero (t := (2 : ZMod 4)) (by decide) (by decide)
    (smul_quotient_eq_zero (Ideal.mem_span_singleton_self 2))
    ((isAdmissible_iff_isPerfect _ h.1).1 h)

/-- The presentation of the discrete ring `ℤ ⧸ 4` by `(2)` and `0` is not as in the source, as the
ideal `(2)` is not perfect. -/
theorem not_hasPerfectKernels_zmod_four :
    ¬ HasPerfectKernels (twoStep (Ideal.span {(2 : ZMod 4)})) := by
  intro h
  have h1 := (resolved_tensor_iff rfl _).1
    ((resolved_tensor_quotient_iff (J := Ideal.span {(2 : ZMod 4)}) bot_le).2
      ((isPerfect_iff_resolved _).1 (h false true (by decide))))
  have : Nontrivial (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}) :=
    Ideal.Quotient.nontrivial_iff.2 (by rw [ne_eq, Ideal.span_singleton_eq_top]; decide)
  exact not_isPerfect_of_smul_eq_zero (t := (2 : ZMod 4)) (by decide) (by decide)
    (M := ModuleCat.of (ZMod 4) (ZMod 4 ⧸ Ideal.span {(2 : ZMod 4)}))
    (smul_quotient_eq_zero (Ideal.mem_span_singleton_self 2)) ((isPerfect_iff_resolved _).2 h1)

section Laurent

variable (k : Type u) [CommRing k]

/-- The ring of functions on the space of Laurent series, presented by the ideals of the functions
that vanish on the series with a pole of order at most `n`. -/
noncomputable def laurentPresentation : ProDiscretePresentation (LaurentFunctions k) ℕ where
  ideal := LaurentFunctions.vanishing k
  antitone := LaurentFunctions.antitone_vanishing
  directed := inferInstance
  isOpen := LaurentFunctions.isOpen_vanishing
  exists_subset _ := LaurentFunctions.exists_vanishing_subset

/-- The functions on the space of Laurent series satisfy the assumption of the source. The functions
on the series with a pole of order at most `n` are an admissible quotient. The value at the series
`0` is a discrete quotient that is not reasonable. -/
theorem isAdmissible_laurentPresentation [Nontrivial k] :
    HasPerfectKernels (laurentPresentation k) ∧
      (∀ n, (laurentPresentation k).IsAdmissible (LaurentFunctions.vanishing k n)) ∧
      IsOpen (RingHom.ker (LaurentFunctions.evalZero k) : Set (LaurentFunctions k)) ∧
      ¬ (laurentPresentation k).IsReasonable (RingHom.ker (LaurentFunctions.evalZero k)) := by
  have hP : HasPerfectKernels (laurentPresentation k) := fun i j h =>
    (isPerfect_iff_resolved _).2 (LaurentFunctions.resolved_map_vanishing h)
  have h0 := LaurentFunctions.vanishing_zero_le_ker_evalZero (k := k)
  exact ⟨hP, isAdmissible_ideal _ hP,
    Submodule.isOpen_mono h0 (LaurentFunctions.isOpen_vanishing 0),
    fun h => LaurentFunctions.not_fg_map_ker_evalZero 0 ((isReasonable_iff_fg_map _).1 h |>.2 _
      (LaurentFunctions.isOpen_vanishing 0) h0)⟩

end Laurent

end Examples

end ComplementaryLemmas.FlatCentral

namespace FlatCentralSanity

/-- Over a field every object is flat. -/
theorem isFlatObj_of_field {K : Type u} [Field K] {C : Type u₁} [Category.{v₁} C]
    (F : C ⥤ ModuleCat.{w} K) (X : C) : F.IsFlatObj X := by
  unfold Functor.IsFlatObj
  infer_instance

/-- `ℚ` is a flat object of `ℤ-mod` (flat, but neither free nor projective). -/
theorem isFlatObj_rat : (𝟭 (ModuleCat.{0} ℤ)).IsFlatObj (ModuleCat.of ℤ ℚ) :=
  IsLocalization.flat ℚ (nonZeroDivisors ℤ)

/-- `ℤ ⧸ 2` is not a flat object of `ℤ-mod`. -/
theorem not_isFlatObj_quotient_two :
    ¬ (𝟭 (ModuleCat.{0} ℤ)).IsFlatObj (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)})) := by
  intro h
  have : Module.Flat ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := h
  have hbot := Module.Flat.torsion_eq_bot (R := ℤ) (M := ℤ ⧸ Ideal.span {(2 : ℤ)})
  have hmem : (Submodule.Quotient.mk 1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) ∈
      Submodule.torsion ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
    change (2 : ℤ) • (Submodule.Quotient.mk 1 : ℤ ⧸ Ideal.span {(2 : ℤ)}) = 0
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨1, rfl⟩
  rw [hbot, Submodule.mem_bot, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton] at hmem
  omega

/-- `R-mod` is flat over `R`: every module is a quotient of a free one. -/
theorem isFlatCat_moduleCat (R : Type u) [CommRing R] : (𝟭 (ModuleCat.{u} R)).IsFlatCat := by
  intro X
  refine ⟨ModuleCat.of R (X →₀ R), ModuleCat.ofHom (Finsupp.linearCombination R id), ?_, ?_⟩
  · exact (ModuleCat.epi_iff_surjective _).2 (Finsupp.linearCombination_id_surjective (R := R) X)
  · show Module.Flat R (X →₀ R)
    infer_instance

/-- Over a field every category is flat. -/
theorem isFlatCat_of_field {K : Type u} [Field K] {C : Type u₁} [Category.{v₁} C]
    (F : C ⥤ ModuleCat.{w} K) : F.IsFlatCat :=
  fun X => ⟨X, 𝟙 X, inferInstance, isFlatObj_of_field F X⟩

/-- Exclusion: the constant functor at `ℤ ⧸ 2` on a nonempty category is not flat over `ℤ`. -/
theorem not_isFlatCat_const_quotient_two :
    ¬ ((Functor.const (Discrete PUnit.{1})).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).IsFlatCat := by
  intro h
  obtain ⟨_X', _p, -, hX'⟩ := h ⟨⟨⟩⟩
  exact not_isFlatObj_quotient_two hX'

/-- The forgetful functor `ZMod 2-mod ⥤ ℤ-mod`. -/
noncomputable abbrev forget2 : ModuleCat.{0} (ZMod 2) ⥤ ModuleCat.{0} ℤ :=
  ModuleCat.restrictScalars (Int.castRingHom (ZMod 2))

/-- Exclusion: `ZMod 2-mod` is not flat over `ℤ` (a `ℤ`-flat `ZMod 2`-module is zero, so no
epimorphism from one reaches `ZMod 2`). -/
theorem not_isFlatCat_zmod_two : ¬ forget2.IsFlatCat := by
  intro h
  obtain ⟨X', p, hp, hX'⟩ := h (ModuleCat.of (ZMod 2) (ZMod 2))
  have hsurj := (ModuleCat.epi_iff_surjective p).1 hp
  obtain ⟨x, hx⟩ := hsurj 1
  have hflat : Module.Flat ℤ (forget2.obj X') := hX'
  have hbot := Module.Flat.torsion_eq_bot (R := ℤ) (M := forget2.obj X')
  have hmem : (show forget2.obj X' from x) ∈ Submodule.torsion ℤ (forget2.obj X') := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
    change (Int.castRingHom (ZMod 2) 2) • x = 0
    rw [show Int.castRingHom (ZMod 2) 2 = 0 from rfl, zero_smul]
  rw [hbot, Submodule.mem_bot] at hmem
  change x = 0 at hmem
  rw [hmem, map_zero] at hx
  exact zero_ne_one hx

section Central

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] {Z : Type u} [CommRing Z] [Linear Z C]

/-- `C_{Z ⧸ Z}` (the zero quotient) consists of the zero objects. -/
theorem torsionBy_top_iff (X : C) : Linear.torsionBy Z ⊤ X ↔ Limits.IsZero X := by
  constructor
  · intro h
    rw [Limits.IsZero.iff_id_eq_zero]
    simpa using h 1 Submodule.mem_top
  · intro h z _
    exact h.eq_of_src _ _

/-- `C_{Z ⧸ 0}` is all of `C`. -/
theorem torsionBy_bot (X : C) : Linear.torsionBy Z ⊥ X := by
  intro z hz
  rw [Submodule.mem_bot] at hz
  rw [hz, zero_smul]

/-- Over an indiscrete algebra (only discrete quotient `0`), every category is pro-flat. -/
theorem isProFlat_of_indiscrete [TopologicalSpace Z] [IndiscreteTopology Z]
    (F : C ⥤ ModuleCat.{w} Z) : F.IsProFlat := by
  intro I hI X hX
  have hI' : I = ⊤ := by
    rcases (IndiscreteTopology.isOpen_iff _).1 hI with h | h
    · have h0 : (0 : Z) ∈ (I : Set Z) := I.zero_mem
      rw [h] at h0
      simp at h0
    · have h1 : (1 : Z) ∈ (I : Set Z) := by rw [h]; trivial
      exact (Ideal.eq_top_iff_one I).2 h1
  have : Subsingleton (Z ⧸ I) := Ideal.Quotient.subsingleton_iff.2 hI'
  have : Module.Free (Z ⧸ I) ((Z ⧸ I) ⊗[Z] F.obj X) := Module.Free.of_subsingleton' _ _
  exact ⟨X, 𝟙 X, hX, inferInstance, inferInstance⟩

end Central

/-- Positive middle case: `2ℤ` kills `ZMod 2` in `ℤ-mod`, so `ZMod 2` lies in `C_{ℤ ⧸ 2}`.
This separates `Linear.torsionBy` from `I = ⊥ ∨ IsZero X`, which agrees with it at `⊥` and `⊤`. -/
theorem torsionBy_zmod_two :
    Linear.torsionBy ℤ (Ideal.span {(2 : ℤ)}) (ModuleCat.of ℤ (ZMod 2)) := by
  intro z hz
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hz
  ext x
  change (c * 2) • x = 0
  rw [mul_smul, two_smul, ZModModule.add_self, smul_zero]

/-- Over a discrete field every category is pro-flat. -/
theorem isProFlat_of_field {K : Type u} [Field K] [TopologicalSpace K] {C : Type u₁}
    [Category.{v₁} C] [Preadditive C] [Linear K C] (F : C ⥤ ModuleCat.{w} K) : F.IsProFlat := by
  intro I _ X hX
  refine ⟨X, 𝟙 X, hX, inferInstance, ?_⟩
  rcases Ideal.eq_bot_or_top I with rfl | rfl
  · have : (⊥ : Ideal K).IsMaximal := Ideal.bot_isMaximal
    let := Ideal.Quotient.field (⊥ : Ideal K)
    infer_instance
  · have : Subsingleton (K ⧸ (⊤ : Ideal K)) := Ideal.Quotient.subsingleton_iff.2 rfl
    have : Module.Free (K ⧸ (⊤ : Ideal K)) ((K ⧸ (⊤ : Ideal K)) ⊗[K] F.obj X) :=
      Module.Free.of_subsingleton' _ _
    infer_instance

/-- Exclusion: over discrete `ℤ`, the constant functor at `ℤ ⧸ 2` on `ℤ-mod` is not pro-flat
(the quotient `ℤ ⧸ 0 = ℤ` would need `ℤ ⧸ 2` flat over `ℤ`). -/
theorem not_isProFlat_const_quotient_two :
    ¬ ((Functor.const (ModuleCat.{0} ℤ)).obj
      (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}))).IsProFlat := by
  intro h
  obtain ⟨_X', -, -, -, hfl⟩ := h ⊥ (isOpen_discrete _) (ModuleCat.of ℤ ℤ) (torsionBy_bot _)
  change Module.Flat (ℤ ⧸ (⊥ : Ideal ℤ))
    ((ℤ ⧸ (⊥ : Ideal ℤ)) ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) at hfl
  have eZ : (ℤ ⧸ (⊥ : Ideal ℤ)) ≃ₗ[ℤ] ℤ := Submodule.quotEquivOfEqBot ⊥ rfl
  have : Module.Flat ℤ (ℤ ⧸ (⊥ : Ideal ℤ)) := Module.Flat.of_linearEquiv eZ
  have hZ : Module.Flat ℤ ((ℤ ⧸ (⊥ : Ideal ℤ)) ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)})) :=
    Module.Flat.trans ℤ (ℤ ⧸ (⊥ : Ideal ℤ)) _
  have e : (ℤ ⧸ Ideal.span {(2 : ℤ)}) ≃ₗ[ℤ]
      (ℤ ⧸ (⊥ : Ideal ℤ)) ⊗[ℤ] (ℤ ⧸ Ideal.span {(2 : ℤ)}) :=
    ((TensorProduct.congr eZ (LinearEquiv.refl ℤ _)).trans (TensorProduct.lid ℤ _)).symm
  exact not_isFlatObj_quotient_two (Module.Flat.of_linearEquiv e)

/-- Exclusion: over discrete `ℤ`, `ZMod 2-mod` is not pro-flat (the discrete quotient `ℤ ⧸ 0`
would need an epimorphism onto `ZMod 2` from a `ℤ`-flat `ZMod 2`-module). -/
theorem not_isProFlat_zmod_two : ¬ forget2.IsProFlat := by
  intro h
  obtain ⟨X', p, -, hp, hfl⟩ :=
    h ⊥ (isOpen_discrete _) (ModuleCat.of (ZMod 2) (ZMod 2)) (torsionBy_bot _)
  have eZ : (ℤ ⧸ (⊥ : Ideal ℤ)) ≃ₗ[ℤ] ℤ := Submodule.quotEquivOfEqBot ⊥ rfl
  have : Module.Flat ℤ (ℤ ⧸ (⊥ : Ideal ℤ)) := Module.Flat.of_linearEquiv eZ
  have hZ : Module.Flat ℤ ((ℤ ⧸ (⊥ : Ideal ℤ)) ⊗[ℤ] forget2.obj X') :=
    Module.Flat.trans ℤ (ℤ ⧸ (⊥ : Ideal ℤ)) _
  have e : forget2.obj X' ≃ₗ[ℤ] (ℤ ⧸ (⊥ : Ideal ℤ)) ⊗[ℤ] forget2.obj X' :=
    ((TensorProduct.congr eZ (LinearEquiv.refl ℤ _)).trans (TensorProduct.lid ℤ _)).symm
  have hflat : Module.Flat ℤ (forget2.obj X') := Module.Flat.of_linearEquiv e
  have hsurj := (ModuleCat.epi_iff_surjective p).1 hp
  obtain ⟨x, hx⟩ := hsurj 1
  have hbot := Module.Flat.torsion_eq_bot (R := ℤ) (M := forget2.obj X')
  have hmem : (show forget2.obj X' from x) ∈ Submodule.torsion ℤ (forget2.obj X') := by
    rw [Submodule.mem_torsion_iff]
    refine ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, ?_⟩
    change (Int.castRingHom (ZMod 2) 2) • x = 0
    rw [show Int.castRingHom (ZMod 2) 2 = 0 from rfl, zero_smul]
  rw [hbot, Submodule.mem_bot] at hmem
  change x = 0 at hmem
  rw [hmem, map_zero] at hx
  exact zero_ne_one hx

/-- If every `z ∈ I` kills `M`, then `(R ⧸ I) ⊗[R] M ≃ₗ[R] M`: the base change to `R ⧸ I` of a
module already killed by `I` is the module itself. -/
noncomputable def quotTensorEquiv {R : Type u} [CommRing R] (I : Ideal R) (M : Type v)
    [AddCommGroup M] [Module R M] (h : ∀ z ∈ I, ∀ m : M, z • m = 0) :
    ((R ⧸ I) ⊗[R] M) ≃ₗ[R] M :=
  TensorProduct.quotTensorEquivQuotSMul M I ≪≫ₗ Submodule.quotEquivOfEqBot _
    (le_bot_iff.1 (Submodule.smul_le.2 fun r hr m _ => by
      rw [Submodule.mem_bot]; exact h r hr m))

/-- In `R-mod` (with Mathlib's `ModuleCat.instLinear`), `X` lies in `C_{R ⧸ I}` exactly when
every `z ∈ I` acts on `X` by `0`, elementwise. -/
theorem torsionBy_iff {R : Type u} [CommRing R] (I : Ideal R) (X : ModuleCat.{v} R) :
    Linear.torsionBy R I X ↔ ∀ z ∈ I, ∀ x : X, z • x = 0 := by
  constructor
  · intro h z hz x
    exact congrArg (fun f => f.hom x) (h z hz)
  · intro h z hz
    ext x
    exact h z hz x

/-- Positive middle case: `R-mod` is pro-flat over `R` (any topology on `R`): each
`C_{R ⧸ I} = (R ⧸ I)-mod` is flat over `R ⧸ I`. This tests the base ring of the flatness
conjunct: measured over `R` instead of `R ⧸ I`, it fails at `R = ℤ`, `I = 2ℤ`, `X = ZMod 2`. -/
theorem isProFlat_moduleCat (R : Type u) [CommRing R] [TopologicalSpace R] :
    (𝟭 (ModuleCat.{u} R)).IsProFlat := by
  intro I _ X hX
  rw [torsionBy_iff] at hX
  let X' := ModuleCat.of R ((R ⧸ I) ⊗[R] (X →₀ R))
  have hX' : ∀ z ∈ I, ∀ x : X', z • x = 0 := by
    intro z hz x
    induction x using TensorProduct.induction_on with
    | zero => rw [smul_zero]
    | tmul a f =>
      rw [TensorProduct.smul_tmul', Algebra.smul_def, Ideal.Quotient.algebraMap_eq,
        Ideal.Quotient.eq_zero_iff_mem.2 hz, zero_mul, TensorProduct.zero_tmul]
    | add x y hx hy => rw [smul_add, hx, hy, add_zero]
  let p : X' →ₗ[R] X := (quotTensorEquiv I X hX).toLinearMap ∘ₗ
    (Finsupp.linearCombination R id).lTensor (R ⧸ I)
  have hp : Function.Surjective p :=
    (quotTensorEquiv I X hX).surjective.comp
      (LinearMap.lTensor_surjective _ (Finsupp.linearCombination_id_surjective R X))
  refine ⟨X', ModuleCat.ofHom p, (torsionBy_iff I X').2 hX',
    (ModuleCat.epi_iff_surjective _).2 hp, ?_⟩
  have e : ((R ⧸ I) ⊗[R] X') ≃ₗ[R ⧸ I] X' :=
    LinearEquiv.extendScalarsOfSurjective Ideal.Quotient.mk_surjective
      (quotTensorEquiv I X' hX')
  have : Module.Flat (R ⧸ I) X' :=
    inferInstanceAs (Module.Flat (R ⧸ I) ((R ⧸ I) ⊗[R] (X →₀ R)))
  exact Module.Flat.of_linearEquiv e

section ModTensor

variable {Z : Type u} [CommRing Z] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- For `A = Z` each object of `C` carries exactly one action: `Z–mod⊗C → C` is bijective on
objects. -/
theorem modTensorCat_self_obj_bijective :
    Function.Bijective (fun M : ModTensorCat Z Z C => M.obj) := by
  refine ⟨fun M N h => ?_, fun X => ⟨⟨X, Algebra.ofId Z (End X)⟩, rfl⟩⟩
  cases M
  cases N
  simp only at h
  subst h
  congr 1
  exact Subsingleton.elim _ _

/-- For `A = Z` every morphism of `C` is a morphism of `Z–mod⊗C`. -/
theorem modTensorCat_self_hom (M N : ModTensorCat Z Z C) (f : M.obj ⟶ N.obj) :
    ∃ g : ModTensorCat.Hom M N, g.hom = f := by
  have hM : M.act = Algebra.ofId Z (End M.obj) := Subsingleton.elim _ _
  have hN : N.act = Algebra.ofId Z (End N.obj) := Subsingleton.elim _ _
  refine ⟨⟨f, fun a => ?_⟩, rfl⟩
  rw [hM, hN, Algebra.ofId_apply, Algebra.ofId_apply, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one]
  change (a • 𝟙 M.obj) ≫ f = f ≫ (a • 𝟙 N.obj)
  rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, Category.comp_id]

/-- `A` acts on the left: `(a * b) · x = a · (b · x)`, i.e. `act (a * b) = act b ≫ act a`. -/
theorem modTensorCat_act_mul {A : Type v} [Ring A] [Algebra Z A] (M : ModTensorCat Z A C)
    (a b : A) : M.act (a * b) = M.act b ≫ M.act a := by
  rw [map_mul, End.mul_def]

end ModTensor

section InternalHom

variable {Z : Type v₁} [CommRing Z] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear Z C]

/-- `Hom_Z(Z, X) = X`. -/
theorem internalHom_self (X : C) :
    Nonempty ((Linear.internalHomFunctor Z Z X).RepresentableBy X) :=
  ⟨{ homEquiv := fun {Y} => (LinearMap.ringLmapEquivSelf Z Z (Y ⟶ X)).symm.toEquiv
     homEquiv_comp := fun {Y Y'} f g => by
      change (LinearMap.ringLmapEquivSelf Z Z (Y ⟶ X)).symm (f ≫ g) =
        Linear.leftComp Z X f ∘ₗ (LinearMap.ringLmapEquivSelf Z Z (Y' ⟶ X)).symm g
      ext
      simp }⟩

/-- `Hom_Z(0, X) = 0`. -/
theorem internalHom_zero (X Y₀ : C) (hY : Limits.IsZero Y₀) :
    Nonempty ((Linear.internalHomFunctor Z PUnit.{v₁ + 1} X).RepresentableBy Y₀) :=
  ⟨{ homEquiv := fun {Y} =>
      { toFun := fun _ => (0 : PUnit.{v₁ + 1} →ₗ[Z] (Y ⟶ X))
        invFun := fun _ => 0
        left_inv := fun f => hY.eq_of_tgt _ _
        right_inv := fun φ => by
          let ψ : PUnit.{v₁ + 1} →ₗ[Z] (Y ⟶ X) := φ
          change 0 = ψ
          ext x
          rw [LinearMap.zero_apply, Subsingleton.elim x 0, map_zero] }
     homEquiv_comp := fun {Y Y'} f g => by
      change (0 : PUnit.{v₁ + 1} →ₗ[Z] (Y ⟶ X)) =
        Linear.leftComp Z X f ∘ₗ (0 : PUnit.{v₁ + 1} →ₗ[Z] (Y' ⟶ X))
      rw [LinearMap.comp_zero] }⟩

/-- `Hom_Z(Z, X) ≅ X` for the chosen representing object. -/
theorem internalHom_self_iso (X : C) [(Linear.internalHomFunctor Z Z X).IsRepresentable] :
    Nonempty (Linear.internalHom Z Z X ≅ X) :=
  ⟨((internalHom_self X).some.isoReprX _).symm⟩

/-- `Hom_Z(0, X)` is a zero object. -/
theorem internalHom_punit_isZero (X : C)
    [(Linear.internalHomFunctor Z PUnit.{v₁ + 1} X).IsRepresentable] :
    Limits.IsZero (Linear.internalHom Z PUnit.{v₁ + 1} X) := by
  rw [Limits.IsZero.iff_id_eq_zero]
  apply (Functor.representableBy
    (Linear.internalHomFunctor Z PUnit.{v₁ + 1} X)).homEquiv.injective
  have key : ∀ φ ψ : PUnit.{v₁ + 1} →ₗ[Z] (Linear.internalHom Z PUnit.{v₁ + 1} X ⟶ X), φ = ψ :=
    fun φ ψ => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]
  exact key _ _

end InternalHom

section Witnesses

open Polynomial Topology

section Padic

variable (p : ℕ) [Fact p.Prime]

theorem coe_span_pow_eq_closedBall (n : ℕ) :
    ((Ideal.span {(p : ℤ_[p]) ^ n} : Ideal ℤ_[p]) : Set ℤ_[p]) =
      Metric.closedBall 0 ((p : ℝ) ^ (-n : ℤ)) := by
  ext x
  rw [SetLike.mem_coe, ← PadicInt.norm_le_pow_iff_mem_span_pow, Metric.mem_closedBall,
    dist_zero_right]

/-- The `p`-adic integers as the pro-discrete ring `ℤ_p = lim_n ℤ_p ⧸ pⁿ`, presented by the open
ideals `pⁿ ℤ_p`. -/
noncomputable def padicPresentation : ProDiscretePresentation ℤ_[p] ℕ where
  ideal n := Ideal.span {(p : ℤ_[p]) ^ n}
  antitone _ _ h := Ideal.span_singleton_le_span_singleton.2 (pow_dvd_pow _ h)
  directed := inferInstance
  isOpen n := by
    rw [coe_span_pow_eq_closedBall]
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    exact IsUltrametricDist.isOpen_closedBall _ (zpow_pos hp _).ne'
  exists_subset U hU := by
    obtain ⟨ε, hε, hU⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
    refine ⟨k, ?_⟩
    rw [coe_span_pow_eq_closedBall]
    exact (Metric.closedBall_subset_ball hk).trans hU

end Padic

/-- The `2`-adic integers `ℤ_2 = lim_n ℤ ⧸ 2ⁿ`, presented by the open ideals `2ⁿ ℤ_2`. -/
noncomputable def padicTwoPresentation : ProDiscretePresentation ℤ_[2] ℕ :=
  padicPresentation 2

/-- The presentation of the `2`-adic integers is not as in the source, as `2ℤ_2 ⧸ 4ℤ_2` is not
perfect over `ℤ_2 ⧸ 4`. So none of the `ℤ_2 ⧸ 2ⁿ` is called admissible, though all are
reasonable. -/
theorem padicTwoPresentation_isReasonable_and_not_isAdmissible (n : ℕ) :
    padicTwoPresentation.IsReasonable (padicTwoPresentation.ideal n) ∧
      ¬ padicTwoPresentation.IsAdmissible (padicTwoPresentation.ideal n) := by
  refine ⟨(ComplementaryLemmas.FlatCentral.isReasonable_iff_fg_map _).2 ⟨padicTwoPresentation.isOpen n,
    fun J _ _ => Ideal.FG.map (IsNoetherian.noetherian _) _⟩, fun h => ?_⟩
  have h2 : ((2 : ℕ) : ℤ_[2]) ≠ 0 := by simp
  have hm {x : ℤ_[2]} : x ∈ padicTwoPresentation.ideal 1 ↔ ((2 : ℕ) : ℤ_[2]) ∣ x := by
    change x ∈ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1} ↔ _
    rw [pow_one, Ideal.mem_span_singleton]
  let q := Ideal.Quotient.mk (Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 2})
  have hq {x : ℤ_[2]} : q x = 0 ↔ ((2 : ℕ) : ℤ_[2]) ^ 2 ∣ x := by
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  let M := ModuleCat.of (ℤ_[2] ⧸ Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 2})
    ((padicTwoPresentation.ideal 1).map q)
  have : Nontrivial M := by
    refine ⟨⟨⟨q (2 : ℕ), Ideal.mem_map_of_mem q (hm.2 dvd_rfl)⟩, 0, fun h0 => ?_⟩⟩
    have h1 := (hq.1 (congrArg Subtype.val h0)).trans (dvd_of_eq (mul_one _).symm)
    rw [sq] at h1
    exact PadicInt.prime_p.not_isUnit (isUnit_of_dvd_one ((mul_dvd_mul_iff_left h2).1 h1))
  refine ComplementaryLemmas.FlatCentral.not_isPerfect_quotient_sq (M := M) h2 (fun m => Subtype.ext ?_)
    (h.1 1 2 (by decide))
  obtain ⟨x, hx, hxm⟩ := (Ideal.mem_map_iff_of_surjective q Ideal.Quotient.mk_surjective).1 m.2
  change q (2 : ℕ) * m.1 = 0
  rw [← hxm, ← map_mul, hq, sq]
  exact mul_dvd_mul_left _ (hm.1 hx)

section ModTensor

/-- The nilpotent Jordan block `e₁ ↦ 0, e₂ ↦ e₁` on `ℚ²`, as an endomorphism in `ℚ-mod`. -/
noncomputable def jordanBlock : End (ModuleCat.of ℚ (Fin 2 → ℚ)) :=
  ModuleCat.ofHom (Matrix.toLin' !![0, 1; 0, 0])

/-- `ℚ²` with `ℚ[X]` acting through the nilpotent Jordan block (the `ℚ[X]`-module
`ℚ[X] ⧸ X²`), an object of `ℚ[X]–mod⊗(ℚ-mod)`. -/
noncomputable def jordanObj : ModTensorCat ℚ ℚ[X] (ModuleCat.{0} ℚ) where
  obj := ModuleCat.of ℚ (Fin 2 → ℚ)
  act := aeval jordanBlock

/-- The action of `X` on `ℚ[X] ⧸ X²` is an endomorphism of it in `ℚ[X]–mod⊗(ℚ-mod)`. -/
noncomputable def jordanActX : ModTensorCat.Hom jordanObj jordanObj where
  hom := jordanBlock
  comm a := by
    change aeval jordanBlock a ≫ jordanBlock = jordanBlock ≫ aeval jordanBlock a
    rw [← End.mul_def, ← End.mul_def]
    have h := ((Commute.all X a).map (aeval jordanBlock)).eq
    rwa [aeval_X] at h

/-- The endomorphism `jordanActX` is not zero. -/
theorem jordanActX_hom_ne_zero : jordanActX.hom ≠ 0 := by
  intro h
  have := congrArg
    (fun f : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) => f.hom ![0, 1] 0) h
  simp [jordanActX, jordanBlock, Matrix.toLin'_apply] at this
  exact one_ne_zero (this.trans rfl)

/-- The transposed nilpotent block `e₁ ↦ e₂, e₂ ↦ 0` on `ℚ²`. -/
noncomputable def transposeBlock : End (ModuleCat.of ℚ (Fin 2 → ℚ)) :=
  ModuleCat.ofHom (Matrix.toLin' !![0, 0; 1, 0])

/-- Exclusion: the transposed block is a morphism of `ℚ-mod` but not of
`ℚ[X]–mod⊗(ℚ-mod)` from `jordanObj` to itself (it does not commute with the action of `X`). -/
theorem not_exists_hom_transposeBlock :
    ¬ ∃ g : ModTensorCat.Hom jordanObj jordanObj, g.hom = transposeBlock := by
  rintro ⟨g, hg⟩
  have h := g.comm X
  rw [hg] at h
  change aeval jordanBlock X ≫ transposeBlock = transposeBlock ≫ aeval jordanBlock X at h
  rw [aeval_X] at h
  have := congrArg
    (fun f : ModuleCat.of ℚ (Fin 2 → ℚ) ⟶ ModuleCat.of ℚ (Fin 2 → ℚ) => f.hom ![1, 0] 0) h
  simp [jordanBlock, transposeBlock, Matrix.toLin'_apply, Matrix.vecHead, Matrix.vecTail] at this

end ModTensor

end Witnesses

end FlatCentralSanity

