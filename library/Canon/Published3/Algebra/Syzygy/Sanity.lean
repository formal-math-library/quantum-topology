import Canon.Algebra.AugmentationIdeal
import Canon.Lemmas.Links3.Algebra.ProjectiveCover
import Canon.Published3.Algebra.Syzygy
import Canon.Published3.Cohomology.SyzygyClass.Sanity

/-!
# Tests for syzygies

The syzygy is unique, vanishes exactly for the projective objects, is additive and preserves
indecomposability; other kernels differ from it by a projective object. Syzygies of modules over
group algebras, over `ℤ/4` and over fields; `ℤ/2` has none over `ℤ`.
-/

namespace Published3.SyzygySanity

universe v u

open CategoryTheory Limits ZeroObject Opposite Links.ProjectiveCover

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {M M' N N' : C}

/-- A kernel of an epimorphism gives a short exact sequence. -/
theorem shortExact_of_iso_kernel {P : C} (p : P ⟶ M) [hp : Epi p] (e : N ≅ kernel p) :
    (ShortComplex.mk (e.hom ≫ kernel.ι p) p (by simp)).ShortExact :=
  { exact := ShortComplex.exact_of_f_is_kernel _
      ((kernelIsKernel p).ofIsoLimit (Fork.ext e.symm (by simp)))
    mono_f := inferInstanceAs (Mono (e.hom ≫ kernel.ι p))
    epi_g := hp }

/-- The syzygy is the first term of the short exact sequence `0 ⟶ Ω M ⟶ P ⟶ M ⟶ 0` whose last
morphism is a projective cover. -/
theorem isSyzygy_iff_shortExact :
    IsSyzygy M N ↔ ∃ (P : C) (i : N ⟶ P) (p : P ⟶ M) (w : i ≫ p = 0),
      IsProjectiveCover p ∧ (ShortComplex.mk i p w).ShortExact := by
  constructor
  · rintro ⟨⟨P, p, hp⟩, ⟨e⟩⟩
    exact ⟨P, _, p, _, hp, shortExact_of_iso_kernel p (hp := hp.2.1) e⟩
  · rintro ⟨P, i, p, w, hp, h⟩
    have := h.mono_f
    exact ⟨⟨P, p, hp⟩, ⟨h.exact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _)⟩⟩

/-- The syzygy of `M` is unique up to isomorphism. -/
theorem nonempty_iso (h : IsSyzygy M N) (h' : IsSyzygy M N') : Nonempty (N ≅ N') := by
  obtain ⟨c, ⟨e⟩⟩ := h
  obtain ⟨c', ⟨e'⟩⟩ := h'
  obtain ⟨φ, hφ⟩ := exists_iso c c'
  exact ⟨e ≪≫ (kernelIsoOfEq hφ).symm ≪≫ kernelIsIsoComp φ.hom c'.π ≪≫ e'.symm⟩

/-- An object isomorphic to the syzygy of `M` is the syzygy of `M`. -/
theorem of_iso (h : IsSyzygy M N) (e : N' ≅ N) : IsSyzygy M N' :=
  h.imp fun _ ⟨e'⟩ => ⟨e ≪≫ e'⟩

/-- Isomorphic objects have the same syzygy. -/
theorem of_iso_left (h : IsSyzygy M N) (e : M ≅ M') : IsSyzygy M' N := by
  obtain ⟨P, i, p, w, hp, hS⟩ := isSyzygy_iff_shortExact.1 h
  have := hS.epi_g
  refine isSyzygy_iff_shortExact.2 ⟨P, i, p ≫ e.hom, by simp [reassoc_of% w],
    ⟨hp.1, inferInstance, fun Q g hg => hp.2.2 g ?_⟩, ShortComplex.shortExact_of_iso
      (ShortComplex.isoMk (S₁ := .mk i p w) (Iso.refl _) (Iso.refl _) e) hS⟩
  have : g ≫ p = (g ≫ p ≫ e.hom) ≫ e.inv := by simp
  rw [this]
  infer_instance

/-- The syzygy vanishes exactly for the projective objects. -/
theorem isSyzygy_zero_iff : IsSyzygy M 0 ↔ Projective M := by
  constructor
  · rintro ⟨c, ⟨e⟩⟩
    have : Mono c.π := Preadditive.mono_of_isZero_kernel _ ((isZero_zero C).of_iso e.symm)
    have := c.isProjectiveCover.2.1
    have := isIso_of_mono_of_epi c.π
    exact Projective.of_iso (asIso c.π) c.isProjectiveCover.1
  · intro h
    refine ⟨⟨M, 𝟙 M, h, inferInstance, fun Q g hg => ?_⟩, ⟨(kernel.ofMono (𝟙 M)).symm⟩⟩
    rwa [Category.comp_id] at hg

/-- The syzygy of a direct sum is the direct sum of the syzygies. -/
theorem isSyzygy_biprod (h : IsSyzygy M N) (h' : IsSyzygy M' N') :
    IsSyzygy (M ⊞ M') (N ⊞ N') := by
  obtain ⟨c, ⟨e⟩⟩ := h
  obtain ⟨c', ⟨e'⟩⟩ := h'
  exact ⟨⟨_, _, isProjectiveCover_map c.isProjectiveCover c'.isProjectiveCover⟩,
    ⟨biprod.mapIso e e' ≪≫ kernelMapIso c.π c'.π⟩⟩

/-- The kernel of every epimorphism from a projective object onto `M` is the syzygy of `M` plus a
projective object. -/
theorem exists_kernel_iso (h : IsSyzygy M N) {P : C} [Projective P] (p : P ⟶ M) [hp : Epi p] :
    ∃ Q : C, Projective Q ∧ Nonempty (kernel p ≅ N ⊞ Q) := by
  obtain ⟨c, ⟨e⟩⟩ := h
  obtain ⟨f, -, -, hf, ⟨e'⟩⟩ := exists_factor c ‹_› p hp
  exact ⟨kernel f, hf, ⟨e' ≪≫ biprod.mapIso e.symm (Iso.refl _)⟩⟩

/-- The syzygy has no injective summand, so that `Ω M ⊞ Q` with `Q` injective, such as a projective
module over a group algebra, is not a syzygy of `M` unless `Q` vanishes. -/
theorem isZero_of_injective (h : IsSyzygy M N) {Q : C} [Injective Q] (r : Retract Q N) :
    IsZero Q := by
  obtain ⟨P, i, p, w, hp, hS⟩ := isSyzygy_iff_shortExact.1 h
  have := hS.mono_f
  let s : P ⟶ Q := Injective.factorThru (𝟙 Q) (r.i ≫ i)
  have hs : r.i ≫ i ≫ s = 𝟙 Q := (Category.assoc _ _ _).symm.trans (Injective.comp_factorThru _ _)
  have : Epi (kernel.ι s) := by
    refine hp.2.2 _ ?_
    have := hp.2.1
    refine epi_of_epi_fac (f := kernel.lift s (𝟙 P - s ≫ r.i ≫ i) (by simp [hs])) (h := p) ?_
    simp [w]
  have h0 : s = 0 := by
    rw [← cancel_epi (kernel.ι s), kernel.condition, comp_zero]
  rw [IsZero.iff_id_eq_zero, ← hs, h0, comp_zero, comp_zero]

/-- If every object has a projective cover and `M` has no projective summand, then `M` is
indecomposable as soon as its syzygy is. -/
theorem indecomposable_left (hC : ∀ X : C, Nonempty (ProjectiveCover X)) (h : IsSyzygy M N)
    (hM : ∀ ⦃Q : C⦄, Projective Q → Retract Q M → IsZero Q) (hN : Indecomposable N) :
    Indecomposable M := by
  refine ⟨fun h0 => hN.1 ?_, fun Y Z e => ?_⟩
  · obtain ⟨e⟩ := nonempty_iso h (isSyzygy_zero_iff.2 h0.projective)
    exact (isZero_zero C).of_iso e
  · obtain ⟨c⟩ := hC Y
    obtain ⟨c'⟩ := hC Z
    have hc : IsSyzygy Y c.heller := ⟨c, ⟨Iso.refl _⟩⟩
    have hc' : IsSyzygy Z c'.heller := ⟨c', ⟨Iso.refl _⟩⟩
    obtain ⟨e'⟩ := nonempty_iso h (of_iso_left (isSyzygy_biprod hc hc') e.symm)
    refine (hN.2 _ _ e').imp (fun h0 => hM ?_ ⟨biprod.inl ≫ e.inv, e.hom ≫ biprod.fst, by simp⟩)
      fun h0 => hM ?_ ⟨biprod.inr ≫ e.inv, e.hom ≫ biprod.snd, by simp⟩
    · exact isSyzygy_zero_iff.1 (of_iso hc ((isZero_zero C).iso h0))
    · exact isSyzygy_zero_iff.1 (of_iso hc' ((isZero_zero C).iso h0))

/-- An object is indecomposable in the opposite category exactly when it is indecomposable. -/
theorem indecomposable_op_iff : Indecomposable (op M) ↔ Indecomposable M := by
  constructor <;> intro hM
  · refine ⟨fun h => hM.1 h.op, fun Y Z e => (hM.2 (op Y) (op Z)
      { hom := biprod.lift (biprod.inl ≫ e.inv).op (biprod.inr ≫ e.inv).op
        inv := biprod.desc (e.hom ≫ biprod.fst).op (e.hom ≫ biprod.snd).op
        hom_inv_id := ?_
        inv_hom_id := ?_ }).imp (fun h => h.unop) fun h => h.unop⟩
    · rw [biprod.lift_desc, ← op_comp, ← op_comp, ← op_add, ← op_id]
      congr 1
      rw [← cancel_mono e.hom]
      ext <;> simp
    · ext <;> simp [← op_comp]
  · refine ⟨fun h => hM.1 h.unop, fun Y Z e => (hM.2 Y.unop Z.unop
      { hom := biprod.lift (biprod.inl ≫ e.inv).unop (biprod.inr ≫ e.inv).unop
        inv := biprod.desc (e.hom ≫ biprod.fst).unop (e.hom ≫ biprod.snd).unop
        hom_inv_id := ?_
        inv_hom_id := ?_ }).imp (fun h => h.op) fun h => h.op⟩
    · rw [biprod.lift_desc, ← unop_comp, ← unop_comp, ← unop_add, ← unop_id_op]
      congr 1
      rw [← cancel_mono e.hom]
      ext <;> simp
    · ext <;> simp [← unop_comp]

/-- If the projective objects are the injective ones, as for the modules over a group algebra, then
`Ω⁻¹ Ω M = M` for every `M` without a projective summand: the short exact sequence of the projective
cover of `M` is that of the injective hull of `Ω M`. -/
theorem isSyzygy_op (hC : ∀ X : C, Projective X ↔ Injective X) (h : IsSyzygy M N)
    (hM : ∀ ⦃Q : C⦄, Projective Q → Retract Q M → IsZero Q) (c : ProjectiveCover (op N)) :
    IsSyzygy (op N) (op M) := by
  obtain ⟨P, i, p, w, hp, hS⟩ := isSyzygy_iff_shortExact.1 h
  have := hS.mono_f
  have := (hC P).1 hp.1
  obtain ⟨f, -, -, hf, ⟨e⟩⟩ := exists_factor c (inferInstanceAs (Projective (op P))) i.op inferInstance
  have := hS.epi_g
  let e' : op M ≅ c.heller ⊞ kernel f := ((cokernelIsCokernel i).coconePointUniqueUpToIso
    hS.exact.gIsCokernel).op ≪≫ (kernelOpOp i).symm ≪≫ e
  have hQ0 : IsZero (kernel f).unop := hM ((hC _).2 inferInstance)
    ⟨(e'.hom ≫ biprod.snd).unop, (biprod.inr ≫ e'.inv).unop, by simp [← unop_comp]⟩
  exact ⟨c, ⟨e' ≪≫ (isoBiprodZero hQ0.op).symm⟩⟩

/-- Heller's operator preserves indecomposability: if the projective objects are the injective ones
and projective covers and injective hulls exist, as for the modules of finite dimension over a group
algebra, then an object without a projective summand is indecomposable exactly when its syzygy is. -/
theorem indecomposable_iff (hC : ∀ X : C, Projective X ↔ Injective X)
    (cover : ∀ X : C, Nonempty (ProjectiveCover X))
    (hull : ∀ X : C, Nonempty (ProjectiveCover (op X))) (h : IsSyzygy M N)
    (hM : ∀ ⦃Q : C⦄, Projective Q → Retract Q M → IsZero Q) :
    Indecomposable M ↔ Indecomposable N := by
  refine ⟨fun h' => ?_, indecomposable_left cover h hM⟩
  obtain ⟨c⟩ := hull N
  refine indecomposable_op_iff.1 (indecomposable_left (fun X => hull X.unop)
    (isSyzygy_op hC h hM c) (fun Q hQ r => ?_) (indecomposable_op_iff.2 h'))
  exact (isZero_of_injective h (Q := Q.unop)
    ⟨r.r.unop, r.i.unop, by rw [← unop_comp, r.retract, unop_id]⟩).op

end Abelian

section Module

/-- Every finitely generated module over an Artinian ring, such as a module of finite dimension over
the group algebra of a finite group, has a syzygy. -/
theorem exists_isSyzygy {R : Type u} [Ring R] [IsArtinianRing R] (M : ModuleCat.{u} R)
    [Module.Finite R M] : ∃ N : ModuleCat.{u} R, IsSyzygy M N :=
  (nonempty_projectiveCover M).elim fun c => ⟨_, c, ⟨Iso.refl _⟩⟩

/-- Over a local ring the syzygy of a nonzero cyclic module is the ideal of relations. -/
theorem isSyzygy_ker {R : Type u} [Ring R] [IsLocalRing R] {M : ModuleCat.{u} R} [Nontrivial M]
    {f : R →ₗ[R] M} (hf : Function.Surjective f) :
    IsSyzygy M (ModuleCat.of R (LinearMap.ker f)) := by
  refine ⟨⟨ModuleCat.of R R, ModuleCat.ofHom f, inferInstance,
    (ModuleCat.epi_iff_surjective _).2 hf, fun Q g hg => (ModuleCat.epi_iff_surjective _).2 ?_⟩,
    ⟨(ModuleCat.kernelIsoKer (ModuleCat.ofHom f)).symm⟩⟩
  obtain ⟨q, hq⟩ := (ModuleCat.epi_iff_surjective _).1 hg (f 1)
  have hq : f (g q) = f 1 := hq
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (add_sub_cancel (g q) (1 : R)) with h | h
  · obtain ⟨u, hu⟩ := h
    exact fun y => ⟨(y * ↑u⁻¹ : R) • q, by
      rw [map_smul, ← hu]
      exact Units.inv_mul_cancel_right y u⟩
  · obtain ⟨u, hu⟩ := h
    have h1 : f (u : R) = 0 := by rw [hu, map_sub, hq, sub_self]
    have h0 : f 1 = 0 := by
      rw [← u.inv_mul, ← smul_eq_mul, map_smul, h1, smul_zero]
    obtain ⟨m, hm⟩ := exists_ne (0 : M)
    obtain ⟨r, rfl⟩ := hf m
    exact absurd (by rw [← mul_one r, ← smul_eq_mul, map_smul, h0, smul_zero]) hm

/-- If the group algebra is local, as for a group of order `p ^ n` in characteristic `p`, then the
syzygy of the trivial module is the augmentation ideal. -/
theorem isSyzygy_augmentationIdeal (k G : Type u) [Field k] [Group G]
    [IsLocalRing (MonoidAlgebra k G)] :
    IsSyzygy (Bialgebra.trivialModule k (MonoidAlgebra k G))
      (ModuleCat.of (MonoidAlgebra k G) (MonoidAlgebra.augmentationIdealB k G)) := by
  have h : Bialgebra.counitAlgHom k (MonoidAlgebra k G) = MonoidAlgebra.lift k k G 1 :=
    by ext; simp
  have h' : LinearMap.ker (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).augmentationLinearMap =
      MonoidAlgebra.augmentationIdealB k G := by
    rw [h]
    rfl
  rw [← h']
  have : Nontrivial (Bialgebra.trivialModule k (MonoidAlgebra k G)) :=
    (Bialgebra.trivialModuleEquiv k (MonoidAlgebra k G)).toEquiv.nontrivial
  exact isSyzygy_ker fun c => ⟨algebraMap k (MonoidAlgebra k G) c,
    (Bialgebra.counitAlgHom k (MonoidAlgebra k G)).commutes c⟩

/-- The trivial module of the group of order `2` in characteristic `2` is its own syzygy, by the
sequence `0 → k → k[ℤ/2] → k → 0`. -/
theorem isSyzygy_trivialModule :
    IsSyzygy (Bialgebra.trivialModule (ZMod 2) GroupOfOrderTwo.A)
      (Bialgebra.trivialModule (ZMod 2) GroupOfOrderTwo.A) := by
  obtain ⟨i, p, w, hS⟩ := GroupOfOrderTwo.exists_shortExact
  have : Nontrivial (Bialgebra.trivialModule (ZMod 2) GroupOfOrderTwo.A) :=
    (Bialgebra.trivialModuleEquiv (ZMod 2) GroupOfOrderTwo.A).toEquiv.nontrivial
  refine of_iso (isSyzygy_ker (f := p.hom) ((ModuleCat.epi_iff_surjective p).1 hS.epi_g)) ?_
  have := hS.mono_f
  exact hS.exact.fIsKernel.conePointUniqueUpToIso (ModuleCat.kernelIsLimit p)

/-- Over a field every module is projective, so that `ℚ` is not a syzygy of itself, although it is the
kernel of the projection `ℚ × ℚ → ℚ`. -/
theorem not_isSyzygy_rat : ¬ IsSyzygy (ModuleCat.of ℚ ℚ) (ModuleCat.of ℚ ℚ) := by
  intro h
  obtain ⟨e⟩ := nonempty_iso h (isSyzygy_zero_iff.2 inferInstance)
  exact not_subsingleton ℚ (ModuleCat.subsingleton_of_isZero ((isZero_zero _).of_iso e))

/-- The group `ℤ/2` has no projective cover over `ℤ` and hence no syzygy: a projective group that
covers it would be divisible by `3`. -/
theorem not_isSyzygy_zmod_two (N : ModuleCat.{0} ℤ) : ¬ IsSyzygy (ModuleCat.of ℤ (ZMod 2)) N := by
  rintro ⟨⟨P, p, hP, hp, hess⟩, -⟩
  have : Module.Projective ℤ P := inferInstance
  have h3 : Function.Surjective ((3 : ℤ) • 𝟙 P : P ⟶ P) := by
    refine (ModuleCat.epi_iff_surjective _).1 (hess _ ?_)
    have : ((3 : ℤ) • 𝟙 P : P ⟶ P) ≫ p = p := by
      ext x
      exact (map_zsmul p.hom (3 : ℤ) x).trans
        ((by decide : ∀ y : ZMod 2, (3 : ℤ) • y = y) (p x))
    rwa [this]
  obtain ⟨x, hx⟩ := (ModuleCat.epi_iff_surjective p).1 hp (1 : ZMod 2)
  have hdvd : ∀ n : ℕ, ∃ y : P, x = (3 : ℤ) ^ n • y := fun n => by
    induction n with
    | zero => exact ⟨x, by simp⟩
    | succ n ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨z, rfl⟩ := h3 y
      exact ⟨z, hy.trans (by rw [pow_succ, mul_smul]; rfl)⟩
  obtain ⟨s, hs⟩ := Module.Projective.out (R := ℤ) (P := P)
  have h0 : s x = 0 := by
    ext a
    by_contra ha
    obtain ⟨n, hn⟩ := Int.finiteMultiplicity_iff.2 ⟨(by decide : (3 : ℤ).natAbs ≠ 1), ha⟩
    obtain ⟨y, hy⟩ := hdvd (n + 1)
    exact hn ⟨s y a, by rw [hy, map_zsmul, Finsupp.smul_apply, smul_eq_mul]⟩
  have hx0 : x = 0 := hs.injective (h0.trans (map_zero s).symm)
  rw [hx0, map_zero] at hx
  exact absurd hx (by decide : ¬ (0 : ZMod 2) = 1)

/-- Over `ℤ/4` the ideal generated by `2` is the syzygy of itself. -/
theorem isSyzygy_ideal :
    IsSyzygy (ModuleCat.of (ZMod 4) (Ideal.span {(2 : ZMod 4)}))
      (ModuleCat.of (ZMod 4) (Ideal.span {(2 : ZMod 4)})) := by
  let f : ZMod 4 →ₗ[ZMod 4] Ideal.span {(2 : ZMod 4)} :=
    LinearMap.toSpanSingleton _ _ ⟨2, Ideal.mem_span_singleton_self 2⟩
  have hf : Function.Surjective f := by
    rintro ⟨x, hx⟩
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 hx
    exact ⟨y, rfl⟩
  have h : LinearMap.ker f = Ideal.span {(2 : ZMod 4)} := by
    ext x
    rw [LinearMap.mem_ker, Ideal.mem_span_singleton', Subtype.ext_iff]
    change x * 2 = 0 ↔ ∃ a, a * 2 = x
    revert x
    decide
  have : Nontrivial (ZMod 4) := ⟨0, 1, by decide⟩
  have : IsLocalRing (ZMod 4) := .of_isUnit_or_isUnit_one_sub_self (by decide)
  have : Nontrivial (Ideal.span {(2 : ZMod 4)}) :=
    ⟨0, ⟨2, Ideal.mem_span_singleton_self 2⟩, fun h => absurd (congrArg Subtype.val h) (by decide)⟩
  have := isSyzygy_ker (M := ModuleCat.of _ _) hf
  rwa [h] at this

open scoped ModuleCat in
/-- The middle term of a short exact sequence has finite dimension if the outer ones do. -/
theorem finite_of_shortExact {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
    {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) (h : Module.Finite k S.X₁)
    (h' : Module.Finite k S.X₃) : Module.Finite k S.X₂ :=
  Module.Finite.of_exact (f := S.f.hom.restrictScalars k) (g := S.g.hom.restrictScalars k)
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1 hS.exact)
    hS.moduleCat_surjective_g

open scoped ModuleCat in
/-- Between modules of finite dimension over an algebra, `Ext¹(M, N')` has a syzygy class exactly
when `N'` is the syzygy of `M` plus a projective module. -/
theorem exists_isSyzygyClass_iff {k : Type v} [Field k] {A : Type u} [Ring A] [Algebra k A]
    {M N N' : ModuleCat.{u} A} [Module.Finite k M] [Module.Finite k N'] (h : IsSyzygy M N) :
    (∃ ω : Abelian.Ext M N' 1, IsSyzygyClass k ω) ↔
      ∃ Q : ModuleCat.{u} A, Projective Q ∧ Nonempty (N' ≅ N ⊞ Q) := by
  constructor
  · rintro ⟨ω, hω⟩
    obtain ⟨P, i, p, w, hS, hP, -⟩ := (SyzygyClassSanity.degree_one_iff ω).1 hω
    have := hS.epi_g
    have := hS.mono_f
    obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_kernel_iso h p
    exact ⟨Q, hQ, ⟨hS.exact.fIsKernel.conePointUniqueUpToIso (limit.isLimit _) ≪≫ e⟩⟩
  · rintro ⟨Q, hQ, ⟨e⟩⟩
    obtain ⟨c, ⟨e'⟩⟩ := h
    have := c.isProjectiveCover.1
    have := c.isProjectiveCover.2.1
    have : Epi (biprod.desc c.π (0 : Q ⟶ M)) :=
      epi_of_epi_fac (f := biprod.inl) (h := c.π) (by simp)
    have hS := shortExact_of_iso_kernel (biprod.desc c.π (0 : Q ⟶ M))
      (e ≪≫ biprod.mapIso e' (Iso.refl Q) ≪≫ (kernelDesc c.π 0 0 (by simp)).symm)
    exact ⟨_, (SyzygyClassSanity.degree_one_iff _).2 ⟨_, _, _, _, hS, inferInstance,
      finite_of_shortExact hS ‹_› ‹_›, rfl⟩⟩

end Module

end Published3.SyzygySanity
