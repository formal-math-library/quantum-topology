import Canon.RingTheory.Almost.Basic
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Abelian.SerreClass.MorphismProperty
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PicardGroup

universe u v

open CategoryTheory TensorProduct

namespace AlmostBasicSanity

variable {R : Type u} [CommRing R]

/-- `R ⧸ I` is almost zero (compare `m · (O/m) = 0`), while `R` itself is not unless `I = ⊥`.
Catalogue: nt-def-almost-zero-module. -/
theorem quotient_isAlmostZero_and_self_not (I : Ideal R) :
    Module.IsTorsionBySet R (R ⧸ I) I ∧ (I ≠ ⊥ → ¬ Module.IsTorsionBySet R R I) := by
  refine ⟨fun x a => ?_, fun hI h => hI (eq_bot_iff.2 fun a ha => ?_)⟩
  · obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact I.mul_mem_right r a.2
  · exact (Submodule.mem_bot R).2 (by simpa using @h 1 ⟨a, ha⟩)

/-- Lemma 4.2: if `I * I = I`, an extension of almost zero modules is almost zero.
Catalogue: nt-def-almost-zero-module. -/
theorem isTorsionBySet_of_exact (I : Ideal R) (hI : I * I = I) {M' M M'' : Type v}
    [AddCommGroup M'] [AddCommGroup M] [AddCommGroup M''] [Module R M'] [Module R M]
    [Module R M''] (f : M' →ₗ[R] M) (g : M →ₗ[R] M'') (hfg : Function.Exact f g)
    (h' : Module.IsTorsionBySet R M' I) (h'' : Module.IsTorsionBySet R M'' I) :
    Module.IsTorsionBySet R M I := by
  rintro x ⟨a, ha⟩
  rw [SetLike.mem_coe, ← hI] at ha
  refine Submodule.mul_induction_on (C := fun a => a • x = 0) ha (fun b hb c hc => ?_)
    (fun a b ha hb => by rw [add_smul, ha, hb, add_zero])
  obtain ⟨y, hy⟩ := (hfg (c • x)).1 (by rw [map_smul]; exact @h'' (g x) ⟨c, hc⟩)
  rw [mul_smul, ← hy, ← map_smul, @h' y ⟨b, hb⟩, map_zero]

/-- For `I = ⊤` only the zero module is almost zero.
Catalogue: nt-def-almost-zero-module. -/
theorem isTorsionBySet_top_iff (N : Type v) [AddCommGroup N] [Module R N] :
    Module.IsTorsionBySet R N (⊤ : Ideal R) ↔ Subsingleton N := by
  refine ⟨fun h => ⟨fun x y => ?_⟩, fun _ x _ => Subsingleton.elim _ _⟩
  rw [← one_smul R x, ← one_smul R y, @h x ⟨1, Submodule.mem_top⟩, @h y ⟨1, Submodule.mem_top⟩]

/-- The map `R ⧸ I → 0` is an almost isomorphism, so `(R ⧸ I)ᵃ ≅ 0` in almost `R`-modules.
Catalogue: nt-def-almost-algebra. -/
theorem isIso_almostificationModule_quotient (I : Ideal R) :
    IsIso (I.almostificationModule.map
      (ModuleCat.ofHom (0 : R ⧸ I →ₗ[R] PUnit.{u + 1}))) :=
  (Ideal.almostIsoModule I).Q_inverts _
    ⟨fun x _ ε hε => by
        have h := (quotient_isAlmostZero_and_self_not I).1
        exact @h x ⟨ε, hε⟩,
      fun _ _ _ => ⟨0, Subsingleton.elim _ _⟩⟩

/-- For `I * I = I` the almost zero `R`-modules form a Serre class of `ModuleCat R`.
Catalogue: nt-def-almost-algebra. -/
theorem isSerreClass_isTorsionBySet (I : Ideal R) (hI : I * I = I) :
    ObjectProperty.IsSerreClass (fun M : ModuleCat.{v} R => Module.IsTorsionBySet R M I) where
  exists_zero := ⟨ModuleCat.of R PUnit, ModuleCat.isZero_of_subsingleton _,
    fun _ _ => Subsingleton.elim _ _⟩
  prop_of_mono f hf hY x a := (ModuleCat.mono_iff_injective f).1 hf <| by
    rw [map_smul, @hY (f x) a, map_zero]
  prop_of_epi f hf hX y a := by
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective f).1 hf y
    rw [← map_smul, @hX x a, map_zero]
  prop_X₂_of_shortExact {S} hS h₁ h₃ := isTorsionBySet_of_exact I hI S.f.hom S.g.hom
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact) h₁ h₃

/-- For `I * I = I` the almost isomorphisms of modules are Mathlib's isomorphisms modulo the
Serre class of almost zero modules.
Catalogue: nt-def-almost-algebra. -/
theorem almostIsoModule_eq_isoModSerre (I : Ideal R) (hI : I * I = I) :
    letI := isSerreClass_isTorsionBySet.{u, v} I hI
    I.almostIsoModule =
      ObjectProperty.isoModSerre (fun M : ModuleCat.{v} R => Module.IsTorsionBySet R M I) := by
  refine MorphismProperty.ext _ _ fun M N f => ?_
  let P : ObjectProperty (ModuleCat.{v} R) := fun M => Module.IsTorsionBySet R M I
  have : P.IsSerreClass := isSerreClass_isTorsionBySet I hI
  rw [ObjectProperty.isoModSerre_iff, ObjectProperty.monoModSerre_iff,
    ObjectProperty.epiModSerre_iff]
  refine Iff.trans ?_ (and_congr (P.prop_iff_of_iso (ModuleCat.kernelIsoKer f))
    (P.prop_iff_of_iso (ModuleCat.cokernelIsoRangeQuotient f))).symm
  refine and_congr ⟨fun h x a => Subtype.ext (h x x.2 a a.2), fun h x hx a ha =>
    congrArg Subtype.val (@h ⟨x, hx⟩ ⟨a, ha⟩)⟩ ⟨fun h q a => ?_, fun h y a ha => ?_⟩
  · induction q using Submodule.Quotient.induction_on with
    | H y =>
      show (a : R) • Submodule.Quotient.mk y = 0
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact LinearMap.mem_range.2 (h y a a.2)
  · have := @h (Submodule.Quotient.mk y) ⟨a, ha⟩
    rwa [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at this

/-- For `I = ⊤` the almost isomorphisms of modules are exactly the bijective linear maps.
Catalogue: nt-def-almost-algebra. -/
theorem almostIsoModule_top_iff {M N : ModuleCat.{v} R} (f : M ⟶ N) :
    (⊤ : Ideal R).almostIsoModule f ↔ Function.Bijective f.hom := by
  constructor
  · rintro ⟨hk, hc⟩
    exact ⟨(injective_iff_map_eq_zero f.hom).2 fun x hx => by
        simpa using hk x hx 1 Submodule.mem_top,
      fun y => by simpa using hc y 1 Submodule.mem_top⟩
  · rintro ⟨hi, hs⟩
    exact ⟨fun x hx ε _ => by rw [(injective_iff_map_eq_zero f.hom).1 hi x hx, smul_zero],
      fun y ε _ => hs (ε • y)⟩

/-- The surjection `V ⧸ 𝔪 → V ⧸ ⊤ = 0` is an almost isomorphism of `V`-algebras, so
`(V ⧸ 𝔪)ᵃ` is isomorphic to the zero almost algebra.
Catalogue: nt-def-almost-algebra. -/
theorem isIso_almostificationAlgebra_quotient (𝔪 : Ideal R) :
    IsIso (𝔪.almostificationAlgebra.map (CommAlgCat.ofHom
      (Ideal.Quotient.factorₐ R (le_top : 𝔪 ≤ ⊤)))) :=
  (Ideal.almostIsoAlgebra 𝔪).Q_inverts _
    ⟨fun x _ ε hε => by
        have h := (quotient_isAlmostZero_and_self_not 𝔪).1
        exact @h x ⟨ε, hε⟩,
      fun y ε _ => ⟨0, Subsingleton.elim (α := R ⧸ (⊤ : Ideal R)) _ _⟩⟩

/-- For `𝔪 = ⊤` the almost isomorphisms of algebras are exactly the bijective algebra maps.
Catalogue: nt-def-almost-algebra. -/
theorem almostIsoAlgebra_top_iff {A B : CommAlgCat.{v} R} (f : A ⟶ B) :
    (⊤ : Ideal R).almostIsoAlgebra f ↔ Function.Bijective f.hom := by
  constructor
  · rintro ⟨hk, hc⟩
    exact ⟨(injective_iff_map_eq_zero f.hom).2 fun x hx => by
        simpa using hk x hx 1 Submodule.mem_top,
      fun y => by simpa using hc y 1 Submodule.mem_top⟩
  · rintro ⟨hi, hs⟩
    exact ⟨fun x hx ε _ => by rw [(injective_iff_map_eq_zero f.hom).1 hi x hx, smul_zero],
      fun y ε _ => hs (ε • y)⟩

/-- For `I = ⊤`, almost finitely generated means finitely generated.
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem almostFG_top_iff (N : Type u) [AddCommGroup N] [Module R N] :
    Module.AlmostFG (⊤ : Ideal R) N ↔ Module.Finite R N := by
  constructor
  · intro h
    obtain ⟨P, hP, f, -, hc⟩ := h 1 Submodule.mem_top
    exact Module.Finite.of_surjective f fun y => by simpa using hc y
  · intro hN ε _
    exact ⟨ModuleCat.of R N, hN, LinearMap.id, fun x hx => by simp [show x = 0 from hx],
      fun y => ⟨ε • y, rfl⟩⟩

/-- An almost zero module is almost finitely generated, however large (approximate by `0`).
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem almostFG_of_isTorsionBySet (I : Ideal R) (N : Type v) [AddCommGroup N] [Module R N]
    (hN : Module.IsTorsionBySet R N I) : Module.AlmostFG I N := fun ε hε =>
  ⟨ModuleCat.of R PUnit, inferInstance, 0, fun _ _ => Subsingleton.elim _ _,
    fun y => ⟨0, by rw [LinearMap.zero_apply]; exact (hN (x := y) (a := ⟨ε, hε⟩)).symm⟩⟩

/-- For `I = ⊤`, almost finitely presented means finitely presented.
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem almostFinitelyPresented_top_iff (N : Type u) [AddCommGroup N] [Module R N] :
    Module.AlmostFinitelyPresented (⊤ : Ideal R) N ↔ Module.FinitePresentation R N := by
  constructor
  · intro h
    obtain ⟨P, hP, f, hk, hc⟩ := h 1 Submodule.mem_top
    have hb : Function.Bijective f :=
      ⟨(injective_iff_map_eq_zero f).2 fun x hx => by simpa using hk x hx,
        fun y => by simpa using hc y⟩
    exact Module.FinitePresentation.of_equiv (LinearEquiv.ofBijective f hb)
  · intro hN ε _
    exact ⟨ModuleCat.of R N, hN, LinearMap.id, fun x hx => by simp [show x = 0 from hx],
      fun y => ⟨ε • y, rfl⟩⟩

/-- Almost finitely presented implies almost finitely generated.
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem AlmostFinitelyPresented.almostFG (I : Ideal R) (N : Type v) [AddCommGroup N]
    [Module R N] (h : Module.AlmostFinitelyPresented I N) : Module.AlmostFG I N := by
  intro ε hε
  obtain ⟨P, hP, f, hk, hc⟩ := h ε hε
  exact ⟨P, inferInstance, f, hk, hc⟩

/-- Uniformly almost finitely generated: one `n` bounds, for every `ε ∈ I`, the number of
elements of `N` whose span contains `ε N`.
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem UniformlyAlmostFG.exists_span (I : Ideal R) (N : Type v) [AddCommGroup N] [Module R N]
    (h : Module.UniformlyAlmostFG I N) : ∃ n : ℕ, ∀ ε ∈ I, ∃ v : Fin n → N,
      ∀ y, ε • y ∈ Submodule.span R (Set.range v) := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, fun ε hε => ?_⟩
  obtain ⟨P, ⟨g, hg⟩, f, -, hc⟩ := hn ε hε
  refine ⟨fun i => f (g (Pi.single i 1)), fun y => ?_⟩
  obtain ⟨p, hp⟩ := hc y
  obtain ⟨w, rfl⟩ := hg p
  rw [← hp, ← Finset.univ_sum_single w, map_sum, map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  have hw : (Pi.single i (w i) : Fin n → R) = w i • Pi.single i 1 := by
    ext j; by_cases hj : j = i <;> simp [hj]
  rw [hw, map_smul, map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Uniformly almost finitely generated implies almost finitely generated.
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem UniformlyAlmostFG.almostFG (I : Ideal R) (N : Type v) [AddCommGroup N] [Module R N]
    (h : Module.UniformlyAlmostFG I N) : Module.AlmostFG I N := by
  intro ε hε
  obtain ⟨n, hn⟩ := h
  obtain ⟨P, ⟨g, hg⟩, f, hk, hc⟩ := hn ε hε
  exact ⟨P, Module.Finite.of_surjective g hg, f, hk, hc⟩

/-- A finitely generated module is uniformly almost finitely generated, for every `I`.
Catalogue: nt-def-almost-finitely-generated-almost-finitely-presented-and-unif. -/
theorem uniformlyAlmostFG_of_finite (I : Ideal R) (N : Type u) [AddCommGroup N] [Module R N]
    [Module.Finite R N] : Module.UniformlyAlmostFG I N := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R N
  exact ⟨n, fun ε _ => ⟨ModuleCat.of R N, ⟨g, hg⟩, LinearMap.id,
    fun x hx => by simp [show x = 0 from hx], fun y => ⟨ε • y, rfl⟩⟩⟩

/-- For `I = ⊤`, almost projective means projective.
Catalogue: nt-def-almost-projective-module. -/
theorem almostProjective_top_iff (N : Type v) [AddCommGroup N] [Module R N] :
    Module.AlmostProjective (⊤ : Ideal R) N ↔ Module.Projective R N := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := h 1 Submodule.mem_top
    exact ⟨⟨s, fun x => by simpa using LinearMap.congr_fun hs x⟩⟩
  · rintro ⟨⟨s, hs⟩⟩ ε _
    exact ⟨ε • s, by ext x; simp [hs x]⟩

/-- An almost zero module is almost projective (it is `0` in the almost category), although
e.g. `R ⧸ I` need not be projective.
Catalogue: nt-def-almost-projective-module. -/
theorem almostProjective_of_isTorsionBySet (I : Ideal R) (N : Type v) [AddCommGroup N]
    [Module R N] (hN : Module.IsTorsionBySet R N I) : Module.AlmostProjective I N :=
  fun ε hε => ⟨0, by ext x; simpa using (hN (x := x) (a := ⟨ε, hε⟩)).symm⟩

/-- For `I = ⊤`, almost flat means flat.
Catalogue: nt-def-flat-module-almost-mathematics. -/
theorem almostFlat_top_iff (N : Type v) [AddCommGroup N] [Module R N] :
    Module.AlmostFlat (⊤ : Ideal R) N ↔ Module.Flat R N := by
  rw [Module.Flat.iff_lTensor_preserves_injective_linearMap]
  constructor
  · intro h X Y _ _ _ _ f hf
    exact (injective_iff_map_eq_zero _).2 fun t ht => by
      simpa using h f hf t ht 1 Submodule.mem_top
  · intro h X Y _ _ _ _ f hf t ht ε _
    rw [(injective_iff_map_eq_zero _).1 (h f hf) t ht, smul_zero]

/-- An almost zero module is almost flat, although e.g. `R ⧸ I` need not be flat.
Catalogue: nt-def-flat-module-almost-mathematics. -/
theorem almostFlat_of_isTorsionBySet (I : Ideal R) (N : Type v) [AddCommGroup N] [Module R N]
    (hN : Module.IsTorsionBySet R N I) : Module.AlmostFlat I N := by
  intro X Y _ _ _ _ f _ t ht ε hε
  clear ht
  induction t using TensorProduct.induction_on with
  | zero => exact smul_zero ε
  | tmul n x => rw [TensorProduct.smul_tmul', hN (x := n) (a := ⟨ε, hε⟩), TensorProduct.zero_tmul]
  | add a b ha hb => rw [smul_add, ha, hb, add_zero]

/-- For `I = ⊤`, almost invertible means `N ⊗ N' ≅ R` for some `N'`.
Catalogue: nt-def-invertible-module. -/
theorem almostInvertible_top_iff (N : Type v) [AddCommGroup N] [Module R N] :
    Module.AlmostInvertible (⊤ : Ideal R) N ↔ ∃ (N' : Type (max u v)) (_ : AddCommGroup N')
      (_ : Module R N'), Nonempty (N ⊗[R] N' ≃ₗ[R] R) := by
  constructor
  · rintro ⟨N', _, _, e, hk, hc⟩
    refine ⟨N', _, _, ⟨LinearEquiv.ofBijective e ⟨(injective_iff_map_eq_zero e).2
      fun t ht => by simpa using hk t ht 1 Submodule.mem_top, fun r => hc r Submodule.mem_top⟩⟩⟩
  · rintro ⟨N', _, _, ⟨e⟩⟩
    exact ⟨N', _, _, e.toLinearMap, fun t ht ε _ => by
      rw [(injective_iff_map_eq_zero e.toLinearMap).1 e.injective t ht, smul_zero],
      fun ε _ => e.surjective ε⟩

/-- For `I = ⊤`, almost invertible implies Mathlib's `Module.Invertible`.
Catalogue: nt-def-invertible-module. -/
theorem AlmostInvertible.invertible_of_top (N : Type v) [AddCommGroup N] [Module R N]
    (h : Module.AlmostInvertible (⊤ : Ideal R) N) : Module.Invertible R N := by
  obtain ⟨N', _, _, ⟨e⟩⟩ := (almostInvertible_top_iff N).1 h
  exact Module.Invertible.left e

/-- The zero module is almost invertible exactly when `I = ⊥`.
Catalogue: nt-def-invertible-module. -/
theorem almostInvertible_punit_iff (I : Ideal R) :
    Module.AlmostInvertible I PUnit.{u + 1} ↔ I = ⊥ := by
  constructor
  · rintro ⟨N', _, _, e, -, hc⟩
    refine eq_bot_iff.2 fun ε hε => (Submodule.mem_bot R).2 ?_
    have key : ∀ t : PUnit.{u + 1} ⊗[R] N', e t = 0 := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => exact map_zero e
      | tmul x y => rw [Subsingleton.elim x 0, TensorProduct.zero_tmul, map_zero]
      | add a b ha hb => rw [map_add, ha, hb, add_zero]
    obtain ⟨t, ht⟩ := hc ε hε
    rw [← ht, key]
  · rintro rfl
    refine ⟨PUnit, inferInstance, inferInstance, 0, fun t _ ε hε => ?_, fun ε hε => ⟨0, ?_⟩⟩
    · rw [(Submodule.mem_bot R).1 hε, zero_smul]
    · rw [(Submodule.mem_bot R).1 hε, map_zero]

end AlmostBasicSanity
