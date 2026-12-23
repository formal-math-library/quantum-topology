/-
Tests for coherent and Azumaya sheaves of algebras.
-/
import Canon.AlgebraicGeometry.Brauer.Azumaya.Sanity
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.ShortProofs.AlgebraSheaf.Azumaya
import Canon.Lemmas.ShortProofs.AlgebraSheaf.Coherent
import Canon.Lemmas.ShortProofs.AlgebraSheafModels
import Canon.Lemmas.ShortProofs.AlgebraSheafProper
import Canon.Lemmas.ShortProofs.AlgebraSheafRestrict
import Canon.Lemmas.ShortProofs.AlgebraSheafScalar
import Canon.Lemmas.ShortProofs.CoherentDomain
import Canon.Lemmas.ShortProofs.QuiverSheaf.AzumayaLocal
import Canon.ShortProofs.AlgebraSheaf
import Mathlib.Algebra.Azumaya.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.LinearAlgebra.Prod
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Tests for sheaves of algebras

The notions agree with quasi-coherent and Azumaya algebras of the library; on a locally Noetherian
scheme coherence is finiteness.  The structure sheaf and the matrices over it are Azumaya
everywhere, the zero algebra only where there is nothing.  The fibres of an Azumaya algebra over
algebraically closed fields are matrix algebras.  The structure sheaf of the spectrum of a
ring is coherent exactly when the ring is: so it is for the polynomials over `ℤ` in countably many
variables, which are not Noetherian, where the functions on the origin are finite and not coherent,
and it is not for a trivial extension of `ℚ` by a space of countable dimension, nor for every
domain.  Coherent algebras restrict to open subschemes, and finite morphisms stay coherent after
base change.
For an affine morphism `f` the sheaf `f_* O_Y` is coherent exactly when `f` is finite, so the
affine line over `ℚ` is not, and two points over `ℚ` give a coherent algebra, locally free of
rank two, that is not Azumaya.  The stalk at the closed point of a discrete valuation ring,
placed at that point, is not quasi-coherent.  The matrices over its spectrum that are scalar at the
closed point have Azumaya sections over every affine open, but are no Azumaya algebra.  The
functions of the first of two points are Azumaya on that point and not on both.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped TensorProduct

namespace ShortProofs.AlgebraSheafSanity

open AlgebraSheaf AlgebraSheafModels AlgebraSheafScalar

variable {X : Scheme.{u}}

/-- For the algebras of the library on a locally Noetherian scheme coherence is quasi-coherence
and finiteness. -/
theorem isCoherent_iff_oAlgebra [IsLocallyNoetherian X] (A : X.OAlgebra) :
    IsCoherent A.sheaf A.structureMap ↔
      A.IsQuasicoherent ∧ ∀ U : X.affineOpens, Module.Finite Γ(X, U) (A.sections U) := by
  constructor
  · rintro ⟨_, hq, hf⟩
    refine ⟨fun U g => ?_, fun U => (hf U).1⟩
    obtain ⟨h1, h2, h3⟩ := hq U g
    refine ⟨h1, fun y => ?_, fun a ha => ?_⟩
    · obtain ⟨a, n, ha⟩ := h2 y
      exact ⟨a, n, ha.trans (congrArg (· * y) (congrArg (A.res (X.basicOpen_le g))
        (map_pow (algebraMap Γ(X, U) (A.sections U)) g n).symm))⟩
    · obtain ⟨n, hn⟩ := h3 a ha
      exact ⟨n, (congrArg (· * a) (map_pow (algebraMap Γ(X, U) (A.sections U)) g n)).trans hn⟩
  · rintro ⟨hq, hf⟩
    refine ⟨A.central, fun U g => ?_, fun U => ⟨hf U, fun n φ => ?_⟩⟩
    swap
    · have := IsLocallyNoetherian.component_noetherian U
      have := hf U
      exact IsNoetherian.noetherian _
    obtain ⟨h1, h2, h3⟩ := hq U g
    refine ⟨h1, fun y => ?_, fun a ha => ?_⟩
    · obtain ⟨a, n, ha⟩ := h2 y
      exact ⟨a, n, ha.trans (congrArg (· * y) (congrArg (A.res (X.basicOpen_le g))
        (map_pow (algebraMap Γ(X, U) (A.sections U)) g n)))⟩
    · obtain ⟨n, hn⟩ := h3 a ha
      exact ⟨n, (congrArg (· * a) (map_pow (algebraMap Γ(X, U) (A.sections U)) g n).symm).trans hn⟩

/-- On the whole scheme the notion is that of an Azumaya algebra of the library. -/
theorem isAzumayaOn_top_iff (A : X.OAlgebra) :
    IsAzumayaOn A.sheaf A.structureMap ⊤ ↔ A.IsAzumaya := by
  constructor
  · rintro ⟨_, hq, ha⟩
    refine ⟨fun U g => ?_, fun U => ha U le_top⟩
    obtain ⟨h1, h2, h3⟩ := hq U g
    refine ⟨h1, fun y => ?_, fun a ha => ?_⟩
    · obtain ⟨a, n, ha⟩ := h2 y
      exact ⟨a, n, ha.trans (congrArg (· * y) (congrArg (A.res (X.basicOpen_le g))
        (map_pow (algebraMap Γ(X, U) (A.sections U)) g n).symm))⟩
    · obtain ⟨n, hn⟩ := h3 a ha
      exact ⟨n, (congrArg (· * a) (map_pow (algebraMap Γ(X, U) (A.sections U)) g n)).trans hn⟩
  · rintro ⟨hq, ha⟩
    refine ⟨A.central, fun U g => ?_, fun U _ => ha U⟩
    obtain ⟨h1, h2, h3⟩ := hq U g
    refine ⟨h1, fun y => ?_, fun a ha => ?_⟩
    · obtain ⟨a, n, ha⟩ := h2 y
      exact ⟨a, n, ha.trans (congrArg (· * y) (congrArg (A.res (X.basicOpen_le g))
        (map_pow (algebraMap Γ(X, U) (A.sections U)) g n)))⟩
    · obtain ⟨n, hn⟩ := h3 a ha
      exact ⟨n, (congrArg (· * a) (map_pow (algebraMap Γ(X, U) (A.sections U)) g n).symm).trans hn⟩

/-- An Azumaya algebra on an open is one on every smaller open. -/
theorem isAzumayaOn_mono {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A} {V W : X.Opens}
    (h : W ≤ V) (hA : IsAzumayaOn A ι V) : IsAzumayaOn A ι W :=
  ⟨hA.choose, hA.choose_spec.1, fun U hU => hA.choose_spec.2 U (hU.trans h)⟩

/-- **The fibres of an Azumaya algebra are matrix algebras**, at the points of `V` with
algebraically closed residue field. -/
theorem isAzumayaOn_fibre {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A} {V : X.Opens}
    (h : IsAzumayaOn A ι V) (hc : IsCentral A ι) (U : X.affineOpens) (hU : (U : X.Opens) ≤ V)
    (p : Ideal Γ(X, U)) [p.IsPrime] [IsAlgClosed p.ResidueField] :
    letI := sectionsAlgebra A ι hc U
    ∃ (n : ℕ) (_ : NeZero n), Nonempty
      (p.ResidueField ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens)) ≃ₐ[p.ResidueField]
        Matrix (Fin n) (Fin n) p.ResidueField) := by
  let := sectionsAlgebra A ι hc U
  obtain ⟨_, _, h⟩ := h
  have := h U hU
  have : IsLocalizedModule p.primeCompl (Algebra.TensorProduct.includeRight :
      A.presheaf.obj (op (U : X.Opens)) →ₐ[Γ(X, U)]
        Localization.AtPrime p ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens))).toLinearMap :=
    inferInstanceAs (IsLocalizedModule _ (TensorProduct.mk _ (Localization.AtPrime p) _ 1))
  exact IsAzumaya.exists_algEquiv_matrix_residueField_tensorProduct p _
    (QuiverSheaf.isAzumaya_of_isLocalizedModule p.primeCompl _ Algebra.TensorProduct.includeRight)

/-- The structure sheaf of a locally Noetherian scheme is coherent and Azumaya everywhere. -/
theorem isCoherent_unit [IsLocallyNoetherian X] :
    IsCoherent X.ringCatSheaf (𝟙 X.ringCatSheaf) ∧
      IsAzumayaOn X.ringCatSheaf (𝟙 X.ringCatSheaf) ⊤ :=
  ⟨(isCoherent_iff_oAlgebra (Scheme.OAlgebra.unit X)).2
      ⟨Scheme.OAlgebra.isQuasicoherent_unit X,
        fun U => ((Scheme.OAlgebra.isAzumaya_unit X).2 U).toFinite⟩,
    (isAzumayaOn_top_iff (Scheme.OAlgebra.unit X)).2 (Scheme.OAlgebra.isAzumaya_unit X)⟩

/-- Two by two matrices over the integers are a coherent algebra, Azumaya everywhere. -/
theorem matrices_coherent_azumaya :
    IsCoherent Scheme.m2Alg.sheaf Scheme.m2Alg.structureMap ∧
      IsAzumayaOn Scheme.m2Alg.sheaf Scheme.m2Alg.structureMap ⊤ :=
  ⟨(isCoherent_iff_oAlgebra Scheme.m2Alg).2
      ⟨Scheme.isAzumaya_m2Alg.1, fun U => (Scheme.isAzumaya_m2Alg.2 U).toFinite⟩,
    (isAzumayaOn_top_iff Scheme.m2Alg).2 Scheme.isAzumaya_m2Alg⟩

/-- The zero algebra is quasi-coherent. -/
theorem isQuasicoherent_zero (X : Scheme.{u}) : (Scheme.zeroAlgebra X).IsQuasicoherent := by
  have hs : ∀ W, Subsingleton ((Scheme.zeroAlgebra X).sections W) := fun W =>
    show Subsingleton PUnit from inferInstance
  exact fun U g => ⟨⟨1, (hs _).elim _ _⟩, fun y => ⟨0, 0, (hs _).elim _ _⟩,
    fun a _ => ⟨0, (hs _).elim _ _⟩⟩

/-- The zero algebra is coherent. -/
theorem zero_coherent : IsCoherent (zero X) (zeroMap X) := by
  change IsCoherent (Scheme.zeroAlgebra X).sheaf (Scheme.zeroAlgebra X).structureMap
  refine ⟨(Scheme.zeroAlgebra X).central, fun U g => ?_, fun U => ?_⟩
  · have hs : ∀ W, Subsingleton ((Scheme.zeroAlgebra X).sections W) := fun W =>
      show Subsingleton PUnit from inferInstance
    exact ⟨⟨1, (hs _).elim _ _⟩, fun y => ⟨0, 0, (hs _).elim _ _⟩,
      fun a _ => ⟨0, (hs _).elim _ _⟩⟩
  · have hs : Subsingleton ((zero X).presheaf.obj (op (U : X.Opens))) :=
      show Subsingleton PUnit from inferInstance
    let := sectionsAlgebra (Scheme.zeroAlgebra X).sheaf (Scheme.zeroAlgebra X).structureMap
      (Scheme.zeroAlgebra X).central U
    have : Subsingleton ((Scheme.zeroAlgebra X).sheaf.presheaf.obj (op (U : X.Opens))) := hs
    refine ⟨⟨Submodule.fg_def.2 ⟨∅, Set.finite_empty,
      Submodule.ext fun x => by simp [Subsingleton.elim x 0]⟩⟩, fun n φ => ?_⟩
    rw [show LinearMap.ker φ = ⊤ from eq_top_iff.2 fun x _ => Subsingleton.elim (φ x) 0]
    exact Module.Finite.fg_top

/-- The zero algebra is Azumaya on the empty open. -/
theorem zero_azumayaOn_bot :
    IsAzumayaOn (zero (Spec (CommRingCat.of ℤ))) (zeroMap (Spec (CommRingCat.of ℤ))) ⊥ := by
  let X := Spec (CommRingCat.of ℤ)
  obtain ⟨hc, hq, hf⟩ := zero_coherent (X := X)
  refine ⟨hc, hq, fun U hU => ?_⟩
  obtain ⟨U, hU'⟩ := U
  obtain rfl : U = ⊥ := le_bot_iff.1 hU
  have := X.sheaf.isTerminalOfEmpty
  have hR : Subsingleton Γ(X, ⊥) := CommRingCat.subsingleton_of_isTerminal this
  letI := sectionsAlgebra (zero X) (zeroMap X) hc ⊥
  have hS : Subsingleton ((zero X).presheaf.obj (op (⊥ : X.Opens))) :=
    show Subsingleton PUnit from inferInstance
  have := (hf ⟨⊥, hU'⟩).1
  exact { eq_of_smul_eq_smul := fun _ => Subsingleton.elim _ _
          out := Module.Projective.out
          bij := ⟨fun a b _ => Subsingleton.elim a b,
            fun φ => ⟨0, LinearMap.ext fun _ => Subsingleton.elim _ _⟩⟩ }

/-- The zero algebra is not Azumaya on the spectrum of the integers. -/
theorem not_zero_azumayaOn_top :
    ¬ IsAzumayaOn (zero (Spec (CommRingCat.of ℤ))) (zeroMap (Spec (CommRingCat.of ℤ))) ⊤ :=
  fun h => by
  have := Scheme.nontrivial_specInt_top
  have h' : Nontrivial PUnit :=
    Scheme.OAlgebra.nontrivial_sections_of_isAzumaya (A := Scheme.zeroAlgebra _) _
      ((isAzumayaOn_top_iff _).1 h)
      ⟨⊤, isAffineOpen_top _⟩
  exact false_of_nontrivial_of_subsingleton PUnit

section Pushforward

variable {Y : Scheme.{u}} (f : Y ⟶ X) [IsAffineHom f]

/-- A pushforward along an affine morphism is quasi-coherent. -/
theorem pushforward_invertsOn (U : X.affineOpens) (g : Γ(X, U)) :
    InvertsOn (pushforward f) (pushforwardMap f) U g := by
  have hW : IsAffineOpen (f ⁻¹ᵁ (U : X.Opens)) := U.2.preimage f
  have hL := hW.isLocalization_of_eq_basicOpen (f.app U g)
    (homOfLE (f.preimage_mono (X.basicOpen_le g))) (Scheme.preimage_basicOpen f g)
  letI := (Y.presheaf.map (homOfLE (f.preimage_mono (X.basicOpen_le g))).op).hom.toAlgebra
  refine ⟨IsLocalization.map_units (M := Submonoid.powers (f.app U g))
    Γ(Y, f ⁻¹ᵁ X.basicOpen g) ⟨_, Submonoid.mem_powers _⟩,
    fun (y : Γ(Y, f ⁻¹ᵁ X.basicOpen g)) => ?_, fun (a : Γ(Y, f ⁻¹ᵁ (U : X.Opens))) ha => ?_⟩
  · obtain ⟨⟨a, ⟨_, n, rfl⟩⟩, h⟩ :=
      IsLocalization.surj (Submonoid.powers (f.app U g)) y
    exact ⟨a, n, h.symm.trans (mul_comm _ _)⟩
  · obtain ⟨⟨_, n, rfl⟩, h⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (f.app U g)) Γ(Y, f ⁻¹ᵁ X.basicOpen g)
        a).1 ha
    exact ⟨n, h⟩

/-- Over a locally Noetherian scheme the pushforward along an affine morphism is coherent exactly
when the morphism is finite. -/
theorem isCoherent_pushforward_iff [IsLocallyNoetherian X] :
    IsCoherent (pushforward f) (pushforwardMap f) ↔ IsFinite f :=
  ⟨fun ⟨_, _, hf⟩ => { finite_app := fun U hU => (hf ⟨U, hU⟩).1 },
    fun h => ⟨fun U c a => mul_comm (G := Γ(Y, f ⁻¹ᵁ U)) _ _, pushforward_invertsOn f,
      fun U => by
        have := IsLocallyNoetherian.component_noetherian U
        let := sectionsAlgebra (pushforward f) (pushforwardMap f)
          (fun U c a => mul_comm (G := Γ(Y, f ⁻¹ᵁ U)) _ _) U
        have hfin : Module.Finite Γ(X, U) ((pushforward f).presheaf.obj (op (U : X.Opens))) :=
          h.finite_app U U.2
        exact ⟨hfin, fun n φ => IsNoetherian.noetherian _⟩⟩⟩

/-- The coherent algebra of an affine morphism stays coherent after base change along any morphism
of locally Noetherian schemes. -/
theorem isCoherent_pushforward_snd {X' : Scheme.{u}} [IsLocallyNoetherian X]
    [IsLocallyNoetherian X'] (g : X' ⟶ X) (h : IsCoherent (pushforward f) (pushforwardMap f)) :
    IsCoherent (pushforward (Limits.pullback.snd f g))
      (pushforwardMap (Limits.pullback.snd f g)) :=
  have := (isCoherent_pushforward_iff f).1 h
  (isCoherent_pushforward_iff _).2 inferInstance

end Pushforward

/-- The affine line over the rationals. -/
def line : Spec (CommRingCat.of (Polynomial ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom Polynomial.C)

/-- Functions on the affine line are not a coherent algebra over a point. -/
theorem not_isCoherent_line : ¬ IsCoherent (pushforward line) (pushforwardMap line) := by
  have : IsAffineHom line := by unfold line; infer_instance
  intro h
  have h' : (Polynomial.C : ℚ →+* Polynomial ℚ).Finite :=
    (IsFinite.SpecMap_iff _).1 ((isCoherent_pushforward_iff line).1 h)
  exact Polynomial.not_finite
    (RingHom.finite_algebraMap.1 (show (algebraMap ℚ (Polynomial ℚ)).Finite from h'))

/-- Two points over the rationals. -/
def twoPoints : Spec (CommRingCat.of (ℚ × ℚ)) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ)))

/-- In a commutative Azumaya algebra all linear endomorphisms commute with multiplications. -/
theorem end_apply_mul {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (hA : IsAzumaya R A)
    (e : Module.End R A) (a b : A) : e (a * b) = a * e b := by
  obtain ⟨t, rfl⟩ := hA.bij.2 e
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply]
    ring
  | add s t hs ht => simp [hs, ht, mul_add]

/-- Two points give a coherent algebra, free of rank two, that is not Azumaya. -/
theorem twoPoints_coherent_not_azumaya :
    IsCoherent (pushforward twoPoints) (pushforwardMap twoPoints) ∧
      ¬ IsAzumayaOn (pushforward twoPoints) (pushforwardMap twoPoints) ⊤ := by
  have : IsAffineHom twoPoints := by unfold twoPoints; infer_instance
  refine ⟨(isCoherent_pushforward_iff twoPoints).2 ((IsFinite.SpecMap_iff _).2
    (RingHom.finite_algebraMap.2 inferInstance)), ?_⟩
  rintro ⟨_, _, h⟩
  let R := CommRingCat.of ℚ
  let S := CommRingCat.of (ℚ × ℚ)
  letI : Algebra Γ(Spec R, ⊤) Γ(Spec S, ⊤) := twoPoints.appTop.hom.toAlgebra
  have hA : IsAzumaya Γ(Spec R, ⊤) Γ(Spec S, ⊤) := h ⟨⊤, isAffineOpen_top _⟩ le_rfl
  let e : Γ(Spec S, ⊤) ≃+* (ℚ × ℚ) := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  let e' : Γ(Spec R, ⊤) ≃+* ℚ := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  have hn : ∀ r, e (algebraMap Γ(Spec R, ⊤) Γ(Spec S, ⊤) r) = (e' r, e' r) := fun r =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (algebraMap ℚ (ℚ × ℚ))))) r
  let swap : Module.End Γ(Spec R, ⊤) Γ(Spec S, ⊤) :=
    { toFun := fun z => e.symm ((e z).2, (e z).1)
      map_add' := fun z w => e.injective (by simp)
      map_smul' := fun r z => e.injective (by simp [Algebra.smul_def, hn]) }
  have h1 := end_apply_mul hA swap (e.symm (1, 0)) (e.symm (1, 0))
  have h2 := congrArg e h1
  simp [swap] at h2

/-- An algebra can be Azumaya on a non-empty open and not on the whole: so are the functions of
one of two points, on that point. -/
theorem exists_azumayaOn_proper :
    ∃ (X : Scheme.{0}) (A : TopCat.Sheaf RingCat.{0} X) (ι : X.ringCatSheaf ⟶ A) (V : X.Opens),
      V ≠ ⊥ ∧ IsAzumayaOn A ι V ∧ ¬ IsAzumayaOn A ι ⊤ :=
  exists_isAzumayaOn_proper

/-- The trivial extension of the rationals by a space of countable dimension. -/
abbrev bigNil : CommRingCat.{0} := CommRingCat.of (TrivSqZeroExt ℚ (ℕ →₀ ℚ))

/-- A quasi-coherent algebra finite on every affine open need not be coherent: on the spectrum of
that extension one nilpotent element is killed by all of them, and no finite set of them spans. -/
theorem unit_not_coherent :
    ¬ IsCoherent (Spec bigNil).ringCatSheaf (𝟙 (Spec bigNil).ringCatSheaf) := by
  rintro ⟨hc, -, hf⟩
  let e : Γ(Spec bigNil, ⊤) ≃+* TrivSqZeroExt ℚ (ℕ →₀ ℚ) :=
    (Scheme.ΓSpecIso bigNil).commRingCatIsoToRingEquiv
  let x : Γ(Spec bigNil, ⊤) := e.symm (TrivSqZeroExt.inr (Finsupp.single 0 1))
  let U : (Spec bigNil).affineOpens := ⟨⊤, isAffineOpen_top _⟩
  let := sectionsAlgebra (Spec bigNil).ringCatSheaf (𝟙 _) hc ⊤
  let φ : (Fin 1 → Γ(Spec bigNil, ⊤)) →ₗ[Γ(Spec bigNil, ⊤)]
      (Spec bigNil).ringCatSheaf.presheaf.obj (op ⊤) :=
    { toFun := fun w => x * w 0
      map_add' := fun w w' => mul_add x (w 0) (w' 0)
      map_smul' := fun c w => mul_left_comm (G := Γ(Spec bigNil, ⊤)) x c (w 0) }
  have hfst : ∀ w ∈ LinearMap.ker φ, (e (w 0)).fst = 0 := by
    intro w hw
    have h0 : x * w 0 = 0 := hw
    have h := congrArg (fun r => (e r).snd 0) h0
    simpa [x, TrivSqZeroExt.snd_mul, map_mul] using h
  obtain ⟨s, hs⟩ := (hf U).2 1 φ
  let T := Submodule.span ℚ ((fun w => (e (w 0)).snd) '' (s : Set (Fin 1 → Γ(Spec bigNil, ⊤))))
  have key : ∀ w ∈ LinearMap.ker φ, (e (w 0)).snd ∈ T := by
    intro w hw
    have hmem := hs ▸ hw
    refine (Submodule.span_induction (p := fun w _ => (e (w 0)).fst = 0 ∧ (e (w 0)).snd ∈ T)
      (fun w hw => ⟨hfst w (hs ▸ Submodule.subset_span hw), Submodule.subset_span ⟨w, hw, rfl⟩⟩)
      (by simp) (fun a b _ _ ha hb => ?_) (fun c a _ ha => ?_) hmem).2
    · rw [Pi.add_apply, map_add, TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, ha.1, hb.1, add_zero]
      exact ⟨rfl, T.add_mem ha.2 hb.2⟩
    · change (e (c * a 0)).fst = 0 ∧ (e (c * a 0)).snd ∈ T
      rw [map_mul, TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha.1, mul_zero]
      simpa using T.smul_mem _ ha.2
  have htop : T = ⊤ := eq_top_iff.2 fun m _ => by
    have hm : (fun _ => e.symm (TrivSqZeroExt.inr m) : Fin 1 → Γ(Spec bigNil, ⊤)) ∈
        LinearMap.ker φ := by
      change x * e.symm (TrivSqZeroExt.inr m) = 0
      rw [← map_mul, TrivSqZeroExt.inr_mul_inr, map_zero]
    simpa using key _ hm
  have hfin : Module.Finite ℚ (ℕ →₀ ℚ) :=
    ⟨htop ▸ Submodule.fg_span ((Finset.finite_toSet s).image _)⟩
  have := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℚ) (ι := ℕ))
  exact not_finite ℕ

/-- The structure sheaf of the spectrum of a ring is coherent exactly when the ring is coherent: the
kernels of maps from finite free modules to the ring are finitely generated. -/
theorem isCoherent_unit_iff (R : CommRingCat.{u}) :
    IsCoherent (Spec R).ringCatSheaf (𝟙 (Spec R).ringCatSheaf) ↔
      ∀ (n : ℕ) (φ : (Fin n → R) →ₗ[R] R), (LinearMap.ker φ).FG :=
  AlgebraSheafCoherent.isCoherent_structureSheaf_iff R

/-- **Maps from free modules of every rank count.**  In a domain a function is killed by zero alone
or is zero, but the structure sheaf of its spectrum need not be coherent. -/
theorem exists_domain_not_coherent :
    ∃ R : CommRingCat.{0}, IsDomain R ∧
      ¬ IsCoherent (Spec R).ringCatSheaf (𝟙 (Spec R).ringCatSheaf) := by
  obtain ⟨φ, hφ⟩ := CoherentRing.exists_ker_not_fg
  exact ⟨CommRingCat.of CoherentRing.constantOnAxis,
    inferInstanceAs (IsDomain CoherentRing.constantOnAxis),
    fun h => hφ ((isCoherent_unit_iff _).1 h 2 φ)⟩

/-- The affine space over the integers with countably many coordinates. -/
abbrev bigSpace : Scheme := Spec (CommRingCat.of (MvPolynomial ℕ ℤ))

/-- That space is not locally Noetherian, but its structure sheaf is coherent. -/
theorem bigSpace_coherent :
    IsCoherent bigSpace.ringCatSheaf (𝟙 bigSpace.ringCatSheaf) ∧ ¬ IsLocallyNoetherian bigSpace :=
  AlgebraSheafCoherent.isCoherent_mvPolynomial

/-- The origin of that space. -/
def origin : Spec (CommRingCat.of ℤ) ⟶ bigSpace :=
  Spec.map (CommRingCat.ofHom MvPolynomial.constantCoeff)

/-- The functions on the origin are a finite algebra and not a coherent one: no finite set of
functions generates the ideal of the origin. -/
theorem not_isCoherent_origin :
    IsFinite origin ∧ ¬ IsCoherent (pushforward origin) (pushforwardMap origin) := by
  refine ⟨(IsFinite.SpecMap_iff _).2 (RingHom.Finite.of_surjective _
    fun n => ⟨MvPolynomial.C n, MvPolynomial.constantCoeff_C _ n⟩), ?_⟩
  rintro ⟨hc, -, hf⟩
  let R := CommRingCat.of (MvPolynomial ℕ ℤ)
  let S := CommRingCat.of ℤ
  let e : Γ(Spec R, ⊤) ≃+* MvPolynomial ℕ ℤ := (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv
  let e' : Γ(Spec S, ⊤) ≃+* ℤ := (Scheme.ΓSpecIso S).commRingCatIsoToRingEquiv
  have hn : ∀ r, e' (origin.appTop.hom r) = MvPolynomial.constantCoeff (e r) := fun r =>
    RingHom.congr_fun (congrArg CommRingCat.Hom.hom (Scheme.ΓSpecIso_naturality
      (CommRingCat.ofHom (MvPolynomial.constantCoeff (R := ℤ) (σ := ℕ))))) r
  let := sectionsAlgebra (pushforward origin) (pushforwardMap origin) hc ⊤
  let φ : (Fin 1 → Γ(Spec R, ⊤)) →ₗ[Γ(Spec R, ⊤)] (pushforward origin).presheaf.obj (op ⊤) :=
    (Algebra.linearMap _ _).comp (LinearMap.proj 0)
  have hφ : ∀ w, w ∈ LinearMap.ker φ ↔ MvPolynomial.constantCoeff (e (w 0)) = 0 := fun w => by
    rw [← hn, map_eq_zero_iff e' e'.injective]
    rfl
  obtain ⟨s, hs⟩ := (hf ⟨⊤, isAffineOpen_top _⟩).2 1 φ
  obtain ⟨k, hk⟩ := (s.biUnion fun w => (e (w 0)).vars).exists_notMem
  let ψ : MvPolynomial ℕ ℤ →ₐ[ℤ] ℤ := MvPolynomial.aeval (Pi.single k 1)
  have key : ∀ w ∈ LinearMap.ker φ, ψ (e (w 0)) = 0 := fun w hw => by
    rw [← hs] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      have h0 := (hφ w).1 (hs ▸ Submodule.subset_span hw)
      exact (MvPolynomial.aeval_eq_constantCoeff_of_vars fun i hi => Pi.single_eq_of_ne (by
        rintro rfl
        exact hk (Finset.mem_biUnion.2 ⟨w, hw, hi⟩)) _).trans (by rw [h0, map_zero])
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  have h1 := key (fun _ => e.symm (MvPolynomial.X k)) ((hφ _).2 (by simp))
  simp [ψ] at h1

/-- The restriction of a coherent algebra to an open subscheme is coherent. -/
theorem isCoherent_restrict {Y : Scheme.{u}} (f : Y ⟶ X) [IsOpenImmersion f]
    {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A} (h : IsCoherent A ι) :
    IsCoherent (AlgebraSheafRestrict.restrict f A) (AlgebraSheafRestrict.restrictMap f ι) :=
  AlgebraSheafRestrict.isCoherent_restrict f h

/-- The spectrum of the formal power series in one variable over the rationals. -/
abbrev disc : Scheme := Spec (CommRingCat.of (PowerSeries ℚ))

/-- The closed point of the disc. -/
abbrev centre : disc := IsLocalRing.closedPoint (PowerSeries ℚ)

/-- The stalk placed at the centre of the disc is not quasi-coherent. -/
theorem skyscraper_not_invertsOn :
    ¬ ∀ (U : disc.affineOpens) (g : Γ(disc, U)),
      InvertsOn (skyscraper centre) (skyscraperMap centre) U g := by
  intro h
  let R := CommRingCat.of (PowerSeries ℚ)
  let x : Γ(disc, ⊤) := (Scheme.ΓSpecIso R).inv (PowerSeries.X : PowerSeries ℚ)
  let σ : disc.presheaf.stalk centre →+* PowerSeries ℚ := (stalkClosedPointIso R).hom.hom
  have hg : σ (disc.presheaf.germ ⊤ centre trivial x) = PowerSeries.X := by
    change (disc.presheaf.germ ⊤ centre trivial ≫ (stalkClosedPointIso R).hom).hom x = _
    rw [show disc.presheaf.germ ⊤ centre trivial ≫ (stalkClosedPointIso R).hom =
      (Scheme.ΓSpecIso R).hom from germ_stalkClosedPointIso_hom R]
    exact (Scheme.ΓSpecIso R).commRingCatIsoToRingEquiv.apply_symm_apply PowerSeries.X
  have hp : centre ∉ disc.basicOpen x := fun hm => by
    have hu := ((disc.mem_basicOpen x centre trivial).1 hm).map σ
    rw [hg] at hu
    simpa using PowerSeries.isUnit_iff_constantCoeff.1 hu
  obtain ⟨n, hn⟩ := (h ⟨⊤, isAffineOpen_top _⟩ x).2.2 1 (funext fun i => absurd i.down hp)
  have h2 : disc.presheaf.germ ⊤ centre trivial x ^ n * 1 = 0 := congrFun hn ⟨trivial⟩
  have h3 := congrArg σ h2
  rw [mul_one, map_pow, hg, map_zero] at h3
  exact pow_ne_zero n PowerSeries.X_ne_zero h3

/-- The stalk placed at the centre of the disc is neither coherent nor, on any open, Azumaya. -/
theorem skyscraper_not_coherent :
    ¬ IsCoherent (skyscraper centre) (skyscraperMap centre) ∧
      ¬ IsAzumayaOn (skyscraper centre) (skyscraperMap centre) ⊥ :=
  ⟨fun ⟨_, h, _⟩ => skyscraper_not_invertsOn h, fun ⟨_, h, _⟩ => skyscraper_not_invertsOn h⟩

/-- **Quasi-coherence counts.**  The two by two matrices over the disc that are scalar at its centre
have Azumaya sections over every affine open, the scalars over the disc and all matrices over the
punctured disc, but are no Azumaya algebra on the disc. -/
theorem scalarAt_not_azumayaOn :
    (∀ U : disc.affineOpens,
      letI := sectionsAlgebra (scalarAt centre) (scalarAtMap centre) (scalarAtMap_central centre) U
      IsAzumaya Γ(disc, U) ((scalarAt centre).presheaf.obj (op (U : disc.Opens)))) ∧
    ¬ IsAzumayaOn (scalarAt centre) (scalarAtMap centre) ⊤ := by
  refine ⟨fun U => isAzumaya_closedPoint (CommRingCat.of (PowerSeries ℚ)) U, ?_⟩
  rintro ⟨_, h, _⟩
  let x : Γ(disc, ⊤) := (Scheme.ΓSpecIso _).inv (PowerSeries.X : PowerSeries ℚ)
  have hx : disc.basicOpen x = PrimeSpectrum.basicOpen (PowerSeries.X : PowerSeries ℚ) :=
    basicOpen_eq_of_affine _
  have hp : centre ∉ disc.basicOpen x := by
    rw [hx]
    exact fun hm => hm ((IsLocalRing.mem_maximalIdeal _).2 fun hu => by
      simpa using PowerSeries.isUnit_iff_constantCoeff.1 hu)
  have hne : Nonempty (disc.basicOpen x) := ⟨⟨(⊥ : PrimeSpectrum (PowerSeries ℚ)), by
    rw [hx]
    exact PowerSeries.X_ne_zero⟩⟩
  obtain ⟨a, n, ha⟩ := (h ⟨⊤, isAffineOpen_top _⟩ x).2.1
    ⟨Matrix.single 0 1 1, mem_scalarSections.2 fun h' => absurd h' hp⟩
  obtain ⟨c, hc⟩ := mem_scalarSections.1 a.2 trivial
  have ha0 : a.1 0 1 = 0 := germ_closedPoint_injective (CommRingCat.of (PowerSeries ℚ))
    (U := ⊤) trivial
    ((congrFun (congrFun hc 0) 1).symm.trans (map_zero _).symm)
  have h1 := congrFun (congrFun (congrArg Subtype.val ha) 0) 1
  replace h1 : disc.presheaf.map (homOfLE (disc.basicOpen_le x)).op (a.1 0 1) =
    (((Matrix.scalar (Fin 2) x ^ n).map (disc.presheaf.map (homOfLE (disc.basicOpen_le x)).op) *
      Matrix.single 0 1 1 : Matrix (Fin 2) (Fin 2) Γ(disc, disc.basicOpen x))) 0 1 := h1
  rw [ha0, map_zero, ← map_pow, ← scalar_map (disc.presheaf.map _).hom] at h1
  have : Nontrivial Γ(disc, disc.basicOpen x) := inferInstance
  have h2 : disc.presheaf.map (homOfLE (disc.basicOpen_le x)).op x = 0 ∧ n ≠ 0 := by
    simpa [Matrix.mul_apply] using h1.symm
  have hu : IsUnit (disc.presheaf.map (homOfLE (disc.basicOpen_le x)).op x) :=
    disc.toRingedSpace.isUnit_res_basicOpen x
  exact hu.ne_zero h2.1

/-- The standard notion: a sheaf of algebras is coherent if the module `M` that it gives is of
finite type and, over every open `U`, each map `O_U^n ⟶ M|_U` has a kernel of finite type. -/
theorem isCoherent_iff_module {A : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
    {ι : X.ringCatSheaf ⟶ A} : IsCoherent A ι ↔ IsCentral A ι ∧ ∀ M : X.Modules,
      M = (SheafOfModules.restrictScalars.{u} ι).obj (SheafOfModules.unit A) →
        M.IsFiniteType ∧ ∀ (U : X.Opens) (n : ℕ)
          (φ : (SheafOfModules.free (ULift.{u} (Fin n)) : U.toScheme.Modules) ⟶ M.restrict U.ι),
          (Limits.kernel φ).IsFiniteType :=
  isCoherent_iff_toModules.trans (and_congr_right' ⟨fun h _ e => e ▸ h, fun h => h _ rfl⟩)

variable {A : TopCat.Sheaf RingCat.{u} X} {ι : X.ringCatSheaf ⟶ A}

/-- Near the point `x` of `V` the sheaf of algebras `A` is étale-locally the algebra of
endomorphisms of a vector bundle: on an affine open `U` inside `V` it becomes `End_S P`, with `P`
finite projective of positive rank, over some étale algebra `S` whose spectrum has `x` in its
image. -/
def IsEtaleLocallyEnd (ι : X.ringCatSheaf ⟶ A) (V : X.Opens) (x : X) : Prop :=
  ∃ (U : X.affineOpens) (_ : Algebra Γ(X, U) (A.presheaf.obj (op (U : X.Opens)))),
    (U : X.Opens) ≤ V ∧
      (∀ c : Γ(X, U), algebraMap Γ(X, U) (A.presheaf.obj (op (U : X.Opens))) c =
        ι.hom.app (op (U : X.Opens)) c) ∧
      ∃ (S : Type u) (_ : CommRing S) (_ : Algebra Γ(X, U) S) (P : Type u) (_ : AddCommGroup P)
        (_ : Module S P), Algebra.Etale Γ(X, U) S ∧
          x ∈ Set.range (Spec.map (CommRingCat.ofHom (algebraMap Γ(X, U) S)) ≫ U.2.fromSpec) ∧
          Module.Finite S P ∧ Module.Projective S P ∧ FaithfulSMul S P ∧
          Nonempty (S ⊗[Γ(X, U)] A.presheaf.obj (op (U : X.Opens)) ≃ₐ[S] Module.End S P)

/-- The notion of the source: a quasi-coherent sheaf of algebras is Azumaya on `V` if étale-locally
on `V` it is the algebra of endomorphisms of a vector bundle of positive rank. -/
theorem isAzumayaOn_iff_etale (hc : IsCentral A ι)
    (hq : ∀ (U : X.affineOpens) (g : Γ(X, U)), InvertsOn A ι U g) (V : X.Opens) :
    IsAzumayaOn A ι V ↔ ∀ x ∈ V, IsEtaleLocallyEnd ι V x :=
  AlgebraSheaf.isAzumayaOn_iff_etale hc hq V

end ShortProofs.AlgebraSheafSanity

end
