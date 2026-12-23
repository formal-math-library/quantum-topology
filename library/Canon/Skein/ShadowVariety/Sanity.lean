/-
Tests of the variety of classical shadows of the skein algebra of a surface.
-/
import Canon.Lemmas.Skein.ComplexPlaneBracket
import Canon.Lemmas.Skein.TorusCenter
import Canon.Lemmas.Skein.TorusCenterNegOne
import Canon.Lemmas.Skein.TorusThreadedBasis
import Canon.Skein.ShadowVariety
import Canon.Skein.SolidTorusStacking
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.Jacobson.Ring

/-!
# Tests of the variety of classical shadows

The variety of classical shadows `Skein.shadowVariety o ζ` is the affine scheme over `ℂ` whose
coordinate ring is the centre of the skein algebra of an oriented surface.

Structure.  The ring of global sections is the centre, with the scalars of `ℂ` going to the
scalars of the centre (`globalSections_structureMap`).  The points are the maximal ideals of the
centre (`pointsEquiv`): a homomorphism of algebras from the centre to `ℂ` gives one, and when
the centre is finitely generated every point is the kernel of exactly one of them.

Values.  For the plane there is one point (`nonempty_unique_points_plane`).  For the annulus the
variety is the affine line: at the point of a complex number `a` the class of the core takes the
value `a` (`exists_equiv_points_annulus`), and the generic point is not closed
(`bot_not_point_annulus`).  For the torus there is one point when `ζ` is not a root of unity and
more than one at `ζ = -1`.

Properties.  The zero set of a central element is closed.  An irreducible representation of
finite dimension has a classical shadow.  The variety depends on the oriented surface up to
diffeomorphism only.
-/

namespace Skein.ShadowVarietySanity

open Polynomial CategoryTheory AlgebraicGeometry
open scoped Manifold ContDiff

section General

variable {K K' : Type*} [Ring K] [Ring K'] [Algebra ℂ K] [Algebra ℂ K']

/-- An isomorphism of algebras restricts to an isomorphism of the centres. -/
noncomputable def centerEquiv (e : K ≃ₐ[ℂ] K') :
    Subalgebra.center ℂ K ≃ₐ[ℂ] Subalgebra.center ℂ K' :=
  AlgEquiv.ofAlgHom
    (((e : K →ₐ[ℂ] K').comp (Subalgebra.center ℂ K).val).codRestrict _ fun z => by
      rw [Subalgebra.mem_center_iff]
      intro b
      have h := Subalgebra.mem_center_iff.1 z.2 (e.symm b)
      have h' := congrArg e h
      rw [map_mul, map_mul, e.apply_symm_apply] at h'
      exact h')
    (((e.symm : K' →ₐ[ℂ] K).comp (Subalgebra.center ℂ K').val).codRestrict _ fun z => by
      rw [Subalgebra.mem_center_iff]
      intro b
      have h := Subalgebra.mem_center_iff.1 z.2 (e b)
      have h' := congrArg e.symm h
      rw [map_mul, map_mul, e.symm_apply_apply] at h'
      exact h')
    (AlgHom.ext fun z => Subtype.ext (e.apply_symm_apply z.1))
    (AlgHom.ext fun z => Subtype.ext (e.symm_apply_apply z.1))

theorem coe_centerEquiv (e : K ≃ₐ[ℂ] K') (z : Subalgebra.center ℂ K) :
    (centerEquiv e z : K') = e z :=
  rfl

end General

section MaxSpec

variable {Z Z' : Type*} [CommRing Z] [CommRing Z']

/-- An isomorphism of commutative rings induces a bijection of the maximal spectra: a maximal
ideal goes to its image. -/
noncomputable def maxSpecEquiv (e : Z ≃+* Z') : MaximalSpectrum Z ≃ MaximalSpectrum Z' where
  toFun y := ⟨y.asIdeal.comap (e.symm : Z' →+* Z),
    Ideal.comap_isMaximal_of_surjective _ e.symm.surjective (K := y.asIdeal) (H := y.isMaximal)⟩
  invFun y := ⟨y.asIdeal.comap (e : Z →+* Z'),
    Ideal.comap_isMaximal_of_surjective _ e.surjective (K := y.asIdeal) (H := y.isMaximal)⟩
  left_inv y := by
    apply MaximalSpectrum.ext
    ext z
    change e.symm (e z) ∈ y.asIdeal ↔ z ∈ y.asIdeal
    rw [e.symm_apply_apply]
  right_inv y := by
    apply MaximalSpectrum.ext
    ext z
    change e (e.symm z) ∈ y.asIdeal ↔ z ∈ y.asIdeal
    rw [e.apply_symm_apply]

theorem mem_maxSpecEquiv (e : Z ≃+* Z') (y : MaximalSpectrum Z) (z : Z) :
    e z ∈ (maxSpecEquiv e y).asIdeal ↔ z ∈ y.asIdeal := by
  change e.symm (e z) ∈ y.asIdeal ↔ z ∈ y.asIdeal
  rw [e.symm_apply_apply]

end MaxSpec

section Characters

variable {Z : Type*} [CommRing Z] [Algebra ℂ Z]

/-- Two homomorphisms of algebras to `ℂ` with the same kernel are equal. -/
theorem algHom_eq_of_ker_eq {χ χ' : Z →ₐ[ℂ] ℂ}
    (h : RingHom.ker (χ : Z →+* ℂ) = RingHom.ker (χ' : Z →+* ℂ)) : χ = χ' := by
  refine AlgHom.ext fun z => ?_
  have hz : z - algebraMap ℂ Z (χ z) ∈ RingHom.ker (χ : Z →+* ℂ) := by
    rw [RingHom.mem_ker]
    change χ (z - algebraMap ℂ Z (χ z)) = 0
    rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  rw [h, RingHom.mem_ker] at hz
  change χ' (z - algebraMap ℂ Z (χ z)) = 0 at hz
  rw [map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_eq_zero] at hz
  exact hz.symm

/-- The point of the maximal spectrum given by a homomorphism of algebras to `ℂ`: its kernel. -/
noncomputable def pointOfAlgHom (χ : Z →ₐ[ℂ] ℂ) : MaximalSpectrum Z :=
  ⟨RingHom.ker (χ : Z →+* ℂ), RingHom.ker_isMaximal_of_surjective (χ : Z →+* ℂ) fun c =>
    ⟨algebraMap ℂ Z c, by
      change χ (algebraMap ℂ Z c) = c
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩⟩

theorem mem_pointOfAlgHom (χ : Z →ₐ[ℂ] ℂ) (z : Z) : z ∈ (pointOfAlgHom χ).asIdeal ↔ χ z = 0 :=
  Iff.rfl

/-- Hilbert's Nullstellensatz for points: in a finitely generated commutative algebra over `ℂ`
every maximal ideal is the kernel of exactly one homomorphism of algebras to `ℂ`. -/
theorem existsUnique_algHom_ker_eq [Algebra.FiniteType ℂ Z] (y : MaximalSpectrum Z) :
    ∃! χ : Z →ₐ[ℂ] ℂ, RingHom.ker (χ : Z →+* ℂ) = y.asIdeal := by
  have hm := y.isMaximal
  let _ := Ideal.Quotient.field y.asIdeal
  have : Algebra.FiniteType ℂ (Z ⧸ y.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ ℂ y.asIdeal)
      (Ideal.Quotient.mkₐ_surjective ℂ y.asIdeal)
  have : Module.Finite ℂ (Z ⧸ y.asIdeal) := finite_of_finite_type_of_isJacobsonRing ℂ _
  have hb : Function.Bijective (algebraMap ℂ (Z ⧸ y.asIdeal)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let ε : ℂ ≃ₐ[ℂ] (Z ⧸ y.asIdeal) := AlgEquiv.ofBijective (Algebra.ofId ℂ _) hb
  have hker : RingHom.ker ((((ε.symm : (Z ⧸ y.asIdeal) →ₐ[ℂ] ℂ).comp
      (Ideal.Quotient.mkₐ ℂ y.asIdeal) : Z →ₐ[ℂ] ℂ)) : Z →+* ℂ) = y.asIdeal := by
    ext z
    rw [RingHom.mem_ker]
    change ε.symm (Ideal.Quotient.mk y.asIdeal z) = 0 ↔ _
    rw [map_eq_zero_iff _ ε.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
  exact ⟨_, hker, fun χ hχ => algHom_eq_of_ker_eq (hχ.trans hker.symm)⟩

/-- The maximal ideals of the ring of complex polynomials in one variable are the kernels of the
evaluations at the complex numbers: the maximal spectrum is the affine line. -/
noncomputable def lineEquiv : ℂ ≃ MaximalSpectrum ℂ[X] :=
  Equiv.ofBijective (fun a => pointOfAlgHom (aeval a)) ⟨fun a b h => by
    have h1 : (X - C a : ℂ[X]) ∈ (pointOfAlgHom (aeval a : ℂ[X] →ₐ[ℂ] ℂ)).asIdeal := by
      rw [mem_pointOfAlgHom]
      simp
    have h' : pointOfAlgHom (aeval a : ℂ[X] →ₐ[ℂ] ℂ) = pointOfAlgHom (aeval b) := h
    rw [h', mem_pointOfAlgHom] at h1
    simpa [sub_eq_zero, eq_comm] using h1, fun y => by
    obtain ⟨χ, hχ, -⟩ := existsUnique_algHom_ker_eq y
    refine ⟨χ X, MaximalSpectrum.ext ?_⟩
    have e : (aeval (χ X) : ℂ[X] →ₐ[ℂ] ℂ) = χ := Polynomial.algHom_ext (by simp)
    change RingHom.ker ((aeval (χ X) : ℂ[X] →ₐ[ℂ] ℂ) : ℂ[X] →+* ℂ) = y.asIdeal
    rw [e, hχ]⟩

theorem mem_lineEquiv (a : ℂ) (p : ℂ[X]) : p ∈ (lineEquiv a).asIdeal ↔ p.eval a = 0 := by
  change aeval a p = 0 ↔ _
  rw [coe_aeval_eq_eval]

/-- The maximal spectrum of the field `ℂ` is one point, the zero ideal. -/
theorem nonempty_unique_maxSpec_complex : Nonempty (Unique (MaximalSpectrum ℂ)) :=
  ⟨{ default := ⟨⊥, Ideal.bot_isMaximal⟩
     uniq := fun y => MaximalSpectrum.ext
      ((Ideal.eq_bot_or_top y.asIdeal).resolve_right y.isMaximal.ne_top) }⟩

end Characters

section Shadow

variable {K : Type*} [Ring K] [Algebra ℂ K] {V : Type*} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] [Nontrivial V]

/-- The central character of an irreducible representation of finite dimension: by Schur's lemma
every central element acts by a scalar, and the central elements acting by zero form a maximal
ideal of the centre; it is the only maximal ideal with this description. -/
theorem existsUnique_maximal_center_of_irreducible (ρ : K →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ W : Submodule ℂ V, (∀ x, W ≤ W.comap (ρ x)) → W = ⊥ ∨ W = ⊤) :
    ∃! y : MaximalSpectrum (Subalgebra.center ℂ K),
      ∀ z : Subalgebra.center ℂ K, z ∈ y.asIdeal ↔ ρ z = 0 := by
  have hsc : ∀ z : Subalgebra.center ℂ K, ∃ c : ℂ, ρ z = c • (1 : Module.End ℂ V) := fun z => by
    obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (ρ z)
    refine ⟨c, ?_⟩
    have hcomm : ∀ x, ρ z * ρ x = ρ x * ρ z := fun x => by
      rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.1 z.2 x]
    rcases hρ (Module.End.eigenspace (ρ z) c) (fun x v hv => by
      rw [Submodule.mem_comap, Module.End.mem_eigenspace_iff]
      rw [Module.End.mem_eigenspace_iff] at hv
      calc ρ z (ρ x v) = (ρ z * ρ x) v := rfl
        _ = (ρ x * ρ z) v := by rw [hcomm]
        _ = ρ x (ρ z v) := rfl
        _ = c • ρ x v := by rw [hv, map_smul]) with h | h
    · exact absurd h (Module.End.hasEigenvalue_iff.1 hc)
    · refine LinearMap.ext fun v => ?_
      have hv : v ∈ Module.End.eigenspace (ρ z) c := h ▸ Submodule.mem_top
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [hv]
      rfl
  choose χ hχ using hsc
  have hinj : ∀ c d : ℂ, c • (1 : Module.End ℂ V) = d • 1 → c = d := fun c d h => by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    have h' := congrArg (fun f : Module.End ℂ V => f v) h
    simp only [LinearMap.smul_apply, Module.End.one_apply] at h'
    exact smul_left_injective ℂ hv h'
  let χhom : Subalgebra.center ℂ K →ₐ[ℂ] ℂ :=
    { toFun := χ
      map_one' := hinj _ _ (by rw [← hχ, one_smul]; exact map_one ρ)
      map_mul' := fun a b => hinj _ _ (by
        rw [← hχ, mul_smul]
        change ρ ((a : K) * (b : K)) = _
        rw [map_mul, hχ a, hχ b, smul_mul_smul_comm, mul_one, mul_smul])
      map_zero' := hinj _ _ (by rw [← hχ, zero_smul]; exact map_zero ρ)
      map_add' := fun a b => hinj _ _ (by
        rw [← hχ, add_smul]
        change ρ ((a : K) + (b : K)) = _
        rw [map_add, hχ a, hχ b])
      commutes' := fun c => hinj _ _ (by
        rw [← hχ]
        change ρ (algebraMap ℂ K c) = _
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        rfl) }
  have hmem : ∀ z : Subalgebra.center ℂ K, z ∈ (pointOfAlgHom χhom).asIdeal ↔ ρ z = 0 := fun z => by
    rw [mem_pointOfAlgHom]
    change χ z = 0 ↔ _
    constructor
    · intro h
      rw [hχ z, h, zero_smul]
    · intro h
      refine hinj _ _ ?_
      rw [← hχ z, h, zero_smul]
  exact ⟨pointOfAlgHom χhom, hmem, fun y hy =>
    MaximalSpectrum.ext (Ideal.ext fun z => (hy z).trans (hmem z).symm)⟩

end Shadow


section Surface

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  (o : Manifold.Orientation I F) (ζ : ℂˣ)

/-! ### The coordinate ring -/

/-- The regular functions on the variety are the central elements of the skein algebra, by the
isomorphism of global sections of a spectrum, and under it the structure map to `Spec ℂ` gives
the scalars. -/
theorem globalSections_structureMap :
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ (shadowVariety o ζ).hom.appTop ≫
        (Scheme.ΓSpecIso (CommRingCat.of (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)))).hom =
      CommRingCat.ofHom (algebraMap ℂ (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))) := by
  change _ ≫ (Spec.map _).appTop ≫ _ = _
  rw [Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]

/-! ### Points, regular functions and classical shadows -/

/-- The points of the variety: the closed points of the scheme. -/
abbrev points : Type :=
  {x : (shadowVariety o ζ).left // IsClosed ({x} : Set (shadowVariety o ζ).left)}

/-- The points of the variety are the maximal ideals of the centre. -/
noncomputable def pointsEquiv :
    points o ζ ≃ MaximalSpectrum (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) where
  toFun y :=
    ⟨(show PrimeSpectrum (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) from y.1).asIdeal,
      (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).1 y.2⟩
  invFun y := ⟨y.toPrimeSpectrum,
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal y.toPrimeSpectrum).2 y.isMaximal⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The zero set of a central element, a regular function on the variety, is closed among the
points of the variety. -/
theorem isClosed_setOf_mem_asIdeal (z : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) :
    IsClosed {y : points o ζ | z ∈ (pointsEquiv o ζ y).asIdeal} := by
  have h : {y : points o ζ | z ∈ (pointsEquiv o ζ y).asIdeal} =
      Subtype.val ⁻¹' (PrimeSpectrum.zeroLocus {z} :
        Set (PrimeSpectrum (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)))) := by
    ext y
    change z ∈ ((show PrimeSpectrum (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)) from y.1).asIdeal :
        Set (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))) ↔
      ({z} : Set (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))) ⊆ _
    exact Set.singleton_subset_iff.symm
  rw [h]
  exact (PrimeSpectrum.isClosed_zeroLocus _).preimage continuous_subtype_val

/-- Every homomorphism of algebras from the centre of the skein algebra to `ℂ` is a point of the
variety of classical shadows, its kernel. -/
theorem existsUnique_point_eq_ker (χ : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) →ₐ[ℂ] ℂ) :
    ∃! y : points o ζ, (pointsEquiv o ζ y).asIdeal =
      RingHom.ker (χ : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) →+* ℂ) :=
  ⟨(pointsEquiv o ζ).symm (pointOfAlgHom χ), rfl, fun _ hy =>
    (pointsEquiv o ζ).injective (MaximalSpectrum.ext hy)⟩

/-- When the centre of the skein algebra is a finitely generated algebra, as it is for a surface
of finite type at a root of unity, every point is the kernel of exactly one homomorphism of
algebras from the centre to `ℂ`. -/
theorem existsUnique_algHom_ker_eq_point
    [Algebra.FiniteType ℂ (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ))] (y : points o ζ) :
    ∃! χ : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) →ₐ[ℂ] ℂ,
      RingHom.ker (χ : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) →+* ℂ) =
        (pointsEquiv o ζ y).asIdeal :=
  existsUnique_algHom_ker_eq (pointsEquiv o ζ y)

/-- **The classical shadow of an irreducible representation.**  A representation of the skein
algebra on a non-zero complex vector space of finite dimension with no invariant subspace other
than zero and the whole space determines one point of the variety of classical shadows: the
central elements that act by zero form a maximal ideal of the centre. -/
theorem existsUnique_shadow_of_irreducible {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] [Nontrivial V] (ρ : SkeinAlgebra o ℂ ζ →ₐ[ℂ] Module.End ℂ V)
    (hρ : ∀ W : Submodule ℂ V, (∀ x, W ≤ W.comap (ρ x)) → W = ⊥ ∨ W = ⊤) :
    ∃! y : points o ζ, ∀ z : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ),
      z ∈ (pointsEquiv o ζ y).asIdeal ↔ ρ z = 0 := by
  obtain ⟨m, hm, huniq⟩ := existsUnique_maximal_center_of_irreducible ρ hρ
  exact ⟨(pointsEquiv o ζ).symm m, hm, fun y hy =>
    (pointsEquiv o ζ).eq_symm_apply.2 (huniq _ hy)⟩

/-! ### Dependence on the surface -/

/-- An orientation-preserving diffeomorphism of oriented surfaces induces a bijection of the
points of the varieties which carries the ideal of a point to its image under the induced
isomorphism of the skein algebras. -/
theorem exists_equiv_of_diffeomorph {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {F' : Type} [TopologicalSpace F'] [ChartedSpace H' F'] [IsManifold I' ∞ F'] [T2Space F']
    (o' : Manifold.Orientation I' F') (Φ : F ≃ₘ^∞⟮I, I'⟯ F') (ho : o.Preserves o' Φ) :
    ∃ φ : points o ζ ≃ points o' ζ,
      ∀ (y : points o ζ) (z : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)),
        centerEquiv (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ) Φ ho) z ∈
            (pointsEquiv o' ζ (φ y)).asIdeal ↔
          z ∈ (pointsEquiv o ζ y).asIdeal := by
  let e := (centerEquiv (SkeinAlgebra.mapAlgEquiv (R := ℂ) (A := ζ) Φ ho)).toRingEquiv
  refine ⟨((pointsEquiv o ζ).trans (maxSpecEquiv e)).trans (pointsEquiv o' ζ).symm, fun y z => ?_⟩
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact mem_maxSpecEquiv e _ z

end Surface

/-! ### The plane -/

section Plane

variable {o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ}

/-- The centre of the skein algebra of the plane is `ℂ`, by the Kauffman bracket. -/
noncomputable def planeCenterEquiv
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
      ComplexPlane.toSpace) (ζ : ℂˣ) : Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) ≃+* ℂ :=
  RingEquiv.ofBijective
    (((ComplexPlane.bracketHom ζ ho).comp (Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ)).val :
      Subalgebra.center ℂ (SkeinAlgebra o ℂ ζ) →ₐ[ℂ] ℂ) : _ →+* ℂ)
    ⟨fun z z' h => Subtype.ext (by
      have h' : ComplexPlane.bracketHom ζ ho (z : SkeinAlgebra o ℂ ζ) =
          ComplexPlane.bracketHom ζ ho (z' : SkeinAlgebra o ℂ ζ) := h
      rw [ComplexPlane.eq_bracketHom_smul_one ζ ho z, h',
        ← ComplexPlane.eq_bracketHom_smul_one ζ ho z']),
    fun c => ⟨algebraMap ℂ _ c, by
      change ComplexPlane.bracketHom ζ ho (algebraMap ℂ (SkeinAlgebra o ℂ ζ) c) = c
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩⟩

/-- **The plane.**  The variety of classical shadows of the skein algebra of the plane has one
point, for every `ζ`: the skein algebra is `ℂ`, by the Kauffman bracket. -/
theorem nonempty_unique_points_plane
    (ho : (thickenedOrientation o).Preserves (Manifold.Orientation.euclidean 3)
      ComplexPlane.toSpace) (ζ : ℂˣ) : Nonempty (Unique (points o ζ)) := by
  obtain ⟨u⟩ := nonempty_unique_maxSpec_complex
  exact ⟨((pointsEquiv o ζ).trans (maxSpecEquiv (planeCenterEquiv ho ζ))).unique⟩

end Plane

/-- There is an orientation of the plane for which the variety of classical shadows has one
point at every `ζ`. -/
theorem exists_orientation_unique_points_plane :
    ∃ o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ, ∀ ζ : ℂˣ, Nonempty (Unique (points o ζ)) := by
  obtain ⟨o, ho⟩ := ComplexPlane.exists_orientation_preserves
  exact ⟨o, fun ζ => nonempty_unique_points_plane ho ζ⟩

/-! ### The annulus -/

section Annulus

/-- The skein algebra of the annulus is commutative, so its centre is the polynomial algebra in
the class of the core. -/
noncomputable def annulusCenterEquiv (ζ : ℂˣ) :
    Subalgebra.center ℂ (SkeinAlgebra annulusOrientation ℂ ζ) ≃ₐ[ℂ] ℂ[X] :=
  ((Subalgebra.equivOfEq _ ⊤ (eq_top_iff.2 fun z _ => Subalgebra.mem_center_iff.2 fun b =>
    (annulusPolynomialEquiv ℂ ζ).injective (by rw [map_mul, map_mul, mul_comm]))).trans
    Subalgebra.topEquiv).trans (annulusPolynomialEquiv ℂ ζ)

/-- **The annulus.**  The variety of classical shadows of the annulus is the affine line: its
points are the complex numbers, and at the point `a` a central element vanishes exactly when its
polynomial in the core vanishes at `a`. -/
theorem exists_equiv_points_annulus (ζ : ℂˣ) :
    ∃ φ : ℂ ≃ points annulusOrientation ζ,
      ∀ (a : ℂ) (z : Subalgebra.center ℂ (SkeinAlgebra annulusOrientation ℂ ζ)),
        z ∈ (pointsEquiv annulusOrientation ζ (φ a)).asIdeal ↔
          (annulusPolynomialEquiv ℂ ζ z).eval a = 0 := by
  refine ⟨(lineEquiv.trans (maxSpecEquiv (annulusCenterEquiv ζ).symm.toRingEquiv)).trans
    (pointsEquiv annulusOrientation ζ).symm, fun a z => ?_⟩
  rw [Equiv.trans_apply, Equiv.apply_symm_apply]
  exact mem_lineEquiv a _

/-- The zero ideal of the centre for the annulus is prime and is not a point of the variety. -/
theorem bot_not_point_annulus (ζ : ℂˣ) (y : points annulusOrientation ζ) :
    (pointsEquiv annulusOrientation ζ y).asIdeal ≠ ⊥ := by
  obtain ⟨φ, hφ⟩ := exists_equiv_points_annulus ζ
  obtain ⟨a, rfl⟩ := φ.surjective y
  intro h
  have hz : (annulusCenterEquiv ζ).symm (X - C a) ∈
      (pointsEquiv annulusOrientation ζ (φ a)).asIdeal := by
    rw [hφ]
    have : annulusPolynomialEquiv ℂ ζ ((annulusCenterEquiv ζ).symm (X - C a) :
        SkeinAlgebra annulusOrientation ℂ ζ) = X - C a :=
      (annulusCenterEquiv ζ).apply_symm_apply _
    rw [this]
    simp
  rw [h, Ideal.mem_bot, map_eq_zero_iff _ (annulusCenterEquiv ζ).symm.injective] at hz
  exact X_sub_C_ne_zero a hz

/-- **The annulus, in the source's setting.**  The centre is a finitely generated algebra without
zero divisors, for every `ζ`: the variety is an irreducible affine variety. -/
theorem finiteType_isDomain_center_annulus (ζ : ℂˣ) :
    Algebra.FiniteType ℂ (Subalgebra.center ℂ (SkeinAlgebra annulusOrientation ℂ ζ)) ∧
      IsDomain (Subalgebra.center ℂ (SkeinAlgebra annulusOrientation ℂ ζ)) :=
  ⟨Algebra.FiniteType.equiv inferInstance (annulusCenterEquiv ζ).symm,
    (annulusCenterEquiv ζ).toRingEquiv.toMulEquiv.isDomain⟩

/-- On the annulus every point of the variety is the kernel of exactly one character of the
centre. -/
theorem existsUnique_algHom_ker_eq_point_annulus (ζ : ℂˣ) (y : points annulusOrientation ζ) :
    ∃! χ : Subalgebra.center ℂ (SkeinAlgebra annulusOrientation ℂ ζ) →ₐ[ℂ] ℂ,
      RingHom.ker (χ : Subalgebra.center ℂ (SkeinAlgebra annulusOrientation ℂ ζ) →+* ℂ) =
        (pointsEquiv annulusOrientation ζ y).asIdeal := by
  have := (finiteType_isDomain_center_annulus ζ).1
  exact existsUnique_algHom_ker_eq_point annulusOrientation ζ y

/-- The variety of classical shadows of the annulus has infinitely many points. -/
theorem infinite_points_annulus (ζ : ℂˣ) : Infinite (points annulusOrientation ζ) := by
  obtain ⟨φ, -⟩ := exists_equiv_points_annulus ζ
  exact Infinite.of_injective φ φ.injective

end Annulus

/-! ### The torus -/

section Torus

/-- **The torus away from the roots of unity.**  When `ζ` is not a root of unity, the centre of
the skein algebra of the torus consists of the scalars, and the variety of classical shadows has
one point. -/
theorem nonempty_unique_points_torus (ζ : ℂˣ) (hζ : ∀ n : ℕ, 0 < n → ζ ^ n ≠ 1) :
    Nonempty (Unique (points Surface.torusOrientation ζ)) := by
  have hA : ∀ n : ℕ, 0 < n → (ζ : ℂ) ^ n ≠ 1 := fun n hn h =>
    hζ n hn (Units.ext (by rw [Units.val_pow_eq_pow_val, h, Units.val_one]))
  have hc := center_skeinAlgebra_torusOrientation ℂ ζ hA
  have : Nontrivial (SkeinAlgebra Surface.torusOrientation ℂ ζ) :=
    nontrivial_skeinAlgebra_torus ℂ ζ
  let e : Subalgebra.center ℂ (SkeinAlgebra Surface.torusOrientation ℂ ζ) ≃+* ℂ :=
    ((Subalgebra.equivOfEq _ _ hc).trans
      (Algebra.botEquiv ℂ (SkeinAlgebra Surface.torusOrientation ℂ ζ))).toRingEquiv
  obtain ⟨u⟩ := nonempty_unique_maxSpec_complex
  exact ⟨((pointsEquiv Surface.torusOrientation ζ).trans (maxSpecEquiv e)).unique⟩

/-- **The torus at the root of unity `-1`.**  The variety of classical shadows of the skein
algebra of the torus at `ζ = -1` has more than one point: the skein algebra is commutative, and
the augmentation by the number of components and its twist by the sign of the second factor are
two homomorphisms to `ℂ` with different kernels. -/
theorem exists_ne_points_torus_neg_one :
    ∃ y y' : points Surface.torusOrientation (-1 : ℂˣ), y ≠ y' := by
  obtain ⟨m, m', h⟩ := exists_maximalSpectrum_center_torus_neg_one_ne
  exact ⟨(pointsEquiv _ _).symm m, (pointsEquiv _ _).symm m', fun h' =>
    h ((pointsEquiv _ _).symm.injective h')⟩

end Torus

end Skein.ShadowVarietySanity
