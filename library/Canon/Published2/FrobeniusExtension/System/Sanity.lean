import Canon.Lemmas.Frobenius.Basic
import Canon.Lemmas.Links3.Subfactor.FrobeniusSystem
import Canon.Lemmas.Subfactor.PimsnerPopa
import Canon.Published2.FrobeniusExtension.System
import Canon.Published3.Subfactor.InclusionFrobenius
import Canon.RingTheory.Frobenius.Form
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Tests for Frobenius extensions
-/

namespace Published2.FrobeniusExtensionTests

section General

variable {k S A : Type*} [CommRing k] [Ring S] [Ring A] [Algebra k S] [Algebra k A]
  {f : S →ₐ[k] A} (F : FrobeniusSystem f)

/-- The pairing `E (a b)` is non-degenerate in its first variable. -/
theorem eq_zero_of_forall_map_mul {a : A} (h : ∀ b, F.E (a * b) = 0) : a = 0 := by
  rw [← F.sum_map_mul a]
  simp [h]

/-- The pairing `E (a b)` is non-degenerate in its second variable. -/
theorem eq_zero_of_forall_mul_map {a : A} (h : ∀ b, F.E (b * a) = 0) : a = 0 := by
  rw [← F.sum_mul_map a]
  simp [h]

/-- On the extension of a ring by itself the map `E` is the multiplication by `E 1`. -/
theorem map_eq_mul_of_id (F : FrobeniusSystem (AlgHom.id k S)) (s : S) : F.E s = s * F.E 1 := by
  simpa using F.map_mul_mul s 1 1

/-- The `E`-index `∑ x i y i` is central. -/
theorem index_central (a : A) : a * ∑ i, F.x i * F.y i = (∑ i, F.x i * F.y i) * a := by
  have h (i : Fin F.n) : a * (F.x i * F.y i) =
      ∑ j, F.x j * (f (F.E (F.y j * a * F.x i)) * F.y i) := by
    conv_lhs => rw [← mul_assoc, ← F.sum_mul_map (a * F.x i), Finset.sum_mul]
    simp only [mul_assoc]
  rw [Finset.mul_sum, Finset.sum_mul]
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum, F.sum_map_mul, mul_assoc]

/-- The `E`-index depends on `E` alone, not on the dual bases. -/
theorem index_unique (F' : FrobeniusSystem f) (h : F.E = F'.E) :
    ∑ i, F.x i * F.y i = ∑ i, F'.x i * F'.y i := by
  simpa using F.sum_mul_left_eq F' h AddMonoidHom.mul (fun a s b => mul_assoc a (f s) b) 1

/-- Let `u` be a unit of `A` that commutes with the image of `S`. Then `a ↦ E (u a)` is again the
map of a Frobenius system. -/
theorem exists_map_mul_unit (u : Aˣ) (hu : ∀ s, f s * u = u * f s) :
    ∃ F' : FrobeniusSystem f, ∀ a, F'.E a = F.E (u * a) := by
  have hu' (s : S) : f s * ↑u⁻¹ = ↑u⁻¹ * f s := by
    rw [Units.eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hu, mul_assoc, Units.mul_inv, mul_one]
  exact ⟨{ E := F.E ∘ₗ LinearMap.mulLeft k (u : A)
           map_mul_mul := fun s a t => by
             simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← F.map_mul_mul]
             simp only [← mul_assoc, hu]
           n := F.n
           x := F.x
           y := fun i => ↑u⁻¹ * F.y i
           sum_mul_map := fun a => by simp [mul_assoc, F.sum_mul_map]
           sum_map_mul := fun a => by
             simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← mul_assoc, hu']
             simp only [mul_assoc, ← Finset.mul_sum]
             simp only [← mul_assoc, F.sum_map_mul]
             simp }, fun _ => rfl⟩

/-- Every ring is a Frobenius extension of itself. -/
theorem isFrobeniusExtension_id : IsFrobeniusExtension (AlgHom.id k S) :=
  ⟨{ E := LinearMap.id
     map_mul_mul := fun _ _ _ => rfl
     n := 1
     x := fun _ => 1
     y := fun _ => 1
     sum_mul_map := by simp
     sum_map_mul := by simp }⟩

/-- The dual bases may be indexed by any finite type. -/
theorem of_fintype {ι : Type*} [Fintype ι] (E : A →ₗ[k] S)
    (h : ∀ s a t, E (f s * a * f t) = s * E a * t) (x y : ι → A)
    (h₁ : ∀ a, ∑ i, x i * f (E (y i * a)) = a) (h₂ : ∀ a, ∑ i, f (E (a * x i)) * y i = a) :
    IsFrobeniusExtension f :=
  let e := (Fintype.equivFin ι).symm
  ⟨{ E := E
     map_mul_mul := h
     n := Fintype.card ι
     x := x ∘ e
     y := y ∘ e
     sum_mul_map := fun a => (e.sum_comp fun i => x i * f (E (y i * a))).trans (h₁ a)
     sum_map_mul := fun a => (e.sum_comp fun i => f (E (a * x i)) * y i).trans (h₂ a) }⟩

/-- Link. The extension given by `f` is a Frobenius extension exactly when `A` has a Frobenius form
over `S`. -/
theorem isFrobeniusExtension_iff_frobeniusForm [Module S A] [IsScalarTower S A A]
    (hf : ∀ s, f s = s • 1) : IsFrobeniusExtension f ↔ Nonempty (FrobeniusForm S A) := by
  have hs (s : S) (a : A) : f s * a = s • a := by rw [hf, smul_one_mul]
  constructor
  · rintro ⟨F⟩
    have h1 (s : S) (a : A) : F.E (s • a) = s * F.E a := by
      simpa [hs] using F.map_mul_mul s a 1
    have h2 (a : A) (s : S) : F.E (a * f s) = F.E a * s := by simpa using F.map_mul_mul 1 a s
    let φ (i : Fin F.n) : A →ₗ[S] S :=
      { toFun a := F.E (a * F.x i)
        map_add' a b := by rw [add_mul, map_add]
        map_smul' s a := by rw [smul_mul_assoc, h1]; rfl }
    have hφ : Fintype.linearCombination S F.y ∘ₗ LinearMap.pi φ = LinearMap.id :=
      LinearMap.ext fun a => by
        simpa [Fintype.linearCombination_apply, hs, φ] using F.sum_map_mul a
    refine ⟨{ toFun := F.E, map_add' := map_add F.E, map_smul' := h1 },
      fun a b => by rw [← hf]; exact h2 a b, .of_split _ _ hφ,
      Module.Finite.of_surjective (Fintype.linearCombination S F.y)
        (LinearMap.surjective_of_comp_eq_id _ _ hφ), fun a b h => ?_, fun g => ?_⟩
    · refine sub_eq_zero.1 (eq_zero_of_forall_mul_map F fun c => ?_)
      rw [mul_sub, map_sub, sub_eq_zero]
      exact LinearMap.congr_fun h c
    · refine ⟨∑ i, F.x i * f (g (F.y i)), LinearMap.ext fun a => ?_⟩
      conv_rhs => rw [← F.sum_map_mul a]
      simp [Finset.mul_sum, ← mul_assoc, h2, hs]
  · rintro ⟨t⟩
    have := t.finite
    have := t.projective
    obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' S A
    obtain ⟨s, hps⟩ := Module.projective_lifting_property p LinearMap.id hp
    refine of_fintype
      { toFun := t.toLinearMap
        map_add' := map_add t.toLinearMap
        map_smul' := fun c a => ?_ } (fun r a c => ?_)
      (fun i => t.dualEquiv.symm (LinearMap.proj i ∘ₗ s)) (fun i => p (Pi.single i 1)) (fun a => ?_)
      fun a => ?_
    · rw [Algebra.smul_def, ← f.commutes, hs, map_smul, smul_eq_mul, ← Algebra.smul_def]
      rfl
    · change t.toLinearMap _ = r * t.toLinearMap a * c
      rw [hf c, t.map_mul_smul_one, hs, map_smul, smul_eq_mul]
    · exact (Finset.sum_congr rfl fun i _ => by rw [hf]; rfl).trans
        (t.sum_dualEquiv_symm_mul_smul_one p s hps a)
    · refine (Finset.sum_congr rfl fun i _ => ?_).trans (FrobeniusForm.sum_smul_generator p s hps a)
      rw [hs]
      exact congrArg (· • _) (t.apply_mul_dualEquiv_symm_apply _ a)

/-- The ring of square matrices is a Frobenius extension of the ring of coefficients: the map `E`
is the trace, and the dual bases are the matrix units `e i j` and `e j i`. -/
theorem isFrobeniusExtension_matrix (m : Type*) [Fintype m] [DecidableEq m] :
    IsFrobeniusExtension (Matrix.scalarAlgHom m k : S →ₐ[k] Matrix m m S) := by
  refine of_fintype (ι := m × m) (Matrix.traceLinearMap m k S) (fun s a t => ?_)
    (fun p => Matrix.single p.1 p.2 1) (fun p => Matrix.single p.2 p.1 1) (fun a => ?_)
    fun a => ?_
  · simp [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
  · conv_rhs => rw [Matrix.matrix_eq_sum_single a]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext
    simp [Matrix.trace_single_mul, Matrix.mul_diagonal, Matrix.single_apply]
  · conv_rhs => rw [Matrix.matrix_eq_sum_single a, Finset.sum_comm]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ext
    simp [Matrix.trace_mul_single, Matrix.diagonal_mul, Matrix.single_apply]

end General

section Field

variable {K A : Type*} [Field K] [Ring A] [Algebra K A]

/-- Over a field, if the elements `x i` are linearly independent, then the `y i` are the dual
basis. -/
theorem map_mul_eq_ite (F : FrobeniusSystem (Algebra.ofId K A)) (h : LinearIndependent K F.x)
    (i j : Fin F.n) : F.E (F.y i * F.x j) = if i = j then 1 else 0 := by
  have h1 : ∑ i, (F.E (F.y i * F.x j) - if i = j then 1 else 0) • F.x i = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [sub_eq_zero]
    conv_rhs => rw [← F.sum_mul_map (F.x j)]
    exact Finset.sum_congr rfl fun i _ => (Algebra.smul_def _ _).trans (Algebra.commutes _ _)
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 h _ h1 i)

/-- A finite-dimensional algebra over a field is a Frobenius extension of the field exactly when
it is a Frobenius algebra, that is, when it has a linear form `φ` for which the pairing `φ (a b)`
is non-degenerate. -/
theorem isFrobeniusExtension_ofId_iff [FiniteDimensional K A] :
    IsFrobeniusExtension (Algebra.ofId K A) ↔
      ∃ φ : A →ₗ[K] K, ∀ a, (∀ b, φ (a * b) = 0) → a = 0 := by
  refine ⟨fun ⟨F⟩ => ⟨F.E, fun a => eq_zero_of_forall_map_mul F⟩, fun ⟨φ, hφ⟩ => ?_⟩
  let B : LinearMap.BilinForm K A := (LinearMap.mul K A).compr₂ φ
  have hB : B.Nondegenerate := LinearMap.BilinForm.Nondegenerate.ofSeparatingLeft hφ
  let b := Module.finBasis K A
  have hb (a : A) (i : Fin (Module.finrank K A)) : φ (B.dualBasis hB b i * a) = b.repr a i := by
    calc B (B.dualBasis hB b i) a = B (B.dualBasis hB b i) (∑ j, b.repr a j • b j) := by
          rw [b.sum_repr]
      _ = b.repr a i := by
          simp only [map_sum, map_smul, LinearMap.BilinForm.apply_dualBasis_left]
          simp
  exact ⟨{ E := φ
           map_mul_mul := fun s a t => by
             rw [Algebra.ofId_apply, Algebra.ofId_apply, ← Algebra.commutes, ← mul_assoc,
               ← map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_right_comm, mul_comm t]
             ring
           n := Module.finrank K A
           x := b
           y := B.dualBasis hB b
           sum_mul_map := fun a => by
             simp only [hb, Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def]
             exact b.sum_repr a
           sum_map_mul := fun a => by
             simp only [Algebra.ofId_apply, ← Algebra.smul_def]
             exact (Finset.sum_congr rfl fun i _ => by
               rw [LinearMap.BilinForm.dualBasis_repr_apply]; rfl).trans
                 ((B.dualBasis hB b).sum_repr a) }⟩

/-- The algebra `K ⊕ V` with `V` a plane of square zero is no Frobenius extension of `K`. -/
theorem not_isFrobeniusExtension_trivSqZeroExt :
    ¬ IsFrobeniusExtension (Algebra.ofId K (TrivSqZeroExt K (K × K))) := by
  rintro ⟨F⟩
  let φ : K × K →ₗ[K] K := F.E ∘ₗ TrivSqZeroExt.inrHom K (K × K)
  obtain ⟨v, hv, h⟩ := (Submodule.ne_bot_iff φ.ker).1 fun h => by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.1 h)
    simp at this
  refine h (TrivSqZeroExt.inr_injective (R := K) ((eq_zero_of_forall_map_mul F fun b => ?_).trans
    (TrivSqZeroExt.inr_zero K).symm))
  have h1 : TrivSqZeroExt.inr v * b = b.fst • (TrivSqZeroExt.inr v : TrivSqZeroExt K (K × K)) := by
    ext <;> simp
  rw [h1, map_smul, show F.E (TrivSqZeroExt.inr v) = 0 from hv, smul_zero]

/-- The complex numbers over the real numbers, with the real part and the bases `1, i` and `1, -i`.
The `E`-index is the degree `2` of the extension. -/
theorem exists_complex : ∃ F : FrobeniusSystem (Algebra.ofId ℝ ℂ),
    (∀ z, F.E z = z.re) ∧ ∑ i, F.x i * F.y i = 2 := by
  refine ⟨{ E := Complex.reLm
            map_mul_mul := fun s a t => by simp [Algebra.ofId_apply]
            n := 2
            x := ![1, Complex.I]
            y := ![1, -Complex.I]
            sum_mul_map := fun a => by
              apply Complex.ext <;> simp [Fin.sum_univ_two, Algebra.ofId_apply]
            sum_map_mul := fun a => by
              apply Complex.ext <;> simp [Fin.sum_univ_two, Algebra.ofId_apply] },
    fun _ => rfl, ?_⟩
  simp [Fin.sum_univ_two]
  norm_num

end Field

/-- A Frobenius system of the inclusion of a subalgebra `N` makes `A` a Frobenius algebra in the
category of `N`-`N`-bimodules. Its counit is the map `E`. -/
theorem inclusionFrobenius_counit {k A : Type} [CommRing k] [Ring A] [Algebra k A]
    {N : Subalgebra k A} (F : FrobeniusSystem N.val) (a : A) :
    (Published3.Subfactor.inclusionFrobenius (fun s t a => F.map_mul_mul s a t) F.sum_mul_coe
      F.sum_coe_mul).v'.hom (Subfactor.inclusionBimodule.equiv N a) =
        Subfactor.regularBimod.equiv k N (F.E a) :=
  rfl

/-- The field of rational numbers is no Frobenius extension of the ring of integers. -/
theorem not_isFrobeniusExtension_rat : ¬ IsFrobeniusExtension (Algebra.ofId ℤ ℚ) := by
  rintro ⟨F⟩
  have h (a : ℚ) : F.E a = 0 := by
    by_contra h0
    have h1 : (2 * F.E a) • (a / (2 * F.E a)) = a := by
      rw [zsmul_eq_mul]
      push_cast
      exact mul_div_cancel₀ a (by simpa using h0)
    have h2 := congrArg F.E h1
    rw [map_smul, smul_eq_mul, mul_comm 2, mul_assoc] at h2
    have := mul_eq_left₀ h0 |>.1 h2
    omega
  exact one_ne_zero (eq_zero_of_forall_map_mul F (a := 1) fun b => h _)

/-- An algebra over a commutative ring is a Frobenius extension of the ring exactly when it is a
Frobenius algebra for some coalgebra structure. -/
theorem isFrobeniusExtension_ofId_iff_frobeniusAlgebra {R A : Type*} [CommRing R] [Ring A]
    [Algebra R A] :
    IsFrobeniusExtension (Algebra.ofId R A) ↔ ∃ c : Coalgebra R A, @FrobeniusAlgebra R A _ _ _ c := by
  constructor
  · rintro ⟨F⟩
    exact ⟨_, FrobeniusAlgebra.of_copairing F.E Finset.univ F.x F.y
      (fun a => by simpa [Algebra.ofId_apply, ← Algebra.smul_def] using F.sum_map_mul a)
      (fun a => by simpa [Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def] using
        F.sum_mul_map a)⟩
  · rintro ⟨c, h⟩
    obtain ⟨T, hT⟩ := FrobeniusAlgebra.exists_comul_one_eq_sum R A
    refine of_fintype (ι := T) Coalgebra.counit (fun s a t => ?_) (fun i => i.1.1) (fun i => i.1.2)
      (fun a => ?_) fun a => ?_
    · rw [Algebra.ofId_apply, Algebra.ofId_apply, ← Algebra.commutes, ← mul_assoc,
        ← map_mul, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_right_comm, mul_comm t]
      ring
    · simp only [Algebra.ofId_apply, ← Algebra.commutes, ← Algebra.smul_def]
      exact (Finset.sum_coe_sort T fun i => Coalgebra.counit (i.2 * a) • i.1).trans
        (FrobeniusAlgebra.sum_counit_mul_smul' T Prod.fst Prod.snd hT a)
    · simp only [Algebra.ofId_apply, ← Algebra.smul_def]
      exact (Finset.sum_coe_sort T fun i => Coalgebra.counit (a * i.1) • i.2).trans
        (FrobeniusAlgebra.sum_counit_mul_smul T Prod.fst Prod.snd hT a)

section VonNeumann

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Let `E` be a conditional expectation of a von Neumann algebra `M` onto `N` with a finite
quasi-basis. Then `M` is a Frobenius extension of `N`. -/
theorem isFrobeniusExtension_of_isQuasiBasis {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : Subfactor.IsExpectation N M E) {ι : Type*} [Fintype ι]
    {b : ι → H →L[ℂ] H} (hb : Subfactor.IsQuasiBasis M E b) :
    IsFrobeniusExtension (StarSubalgebra.inclusion
      (show N.toStarSubalgebra ≤ M.toStarSubalgebra from hE.le)).toAlgHom :=
  of_fintype
    { toFun := fun a => ⟨E a, hE.map_mem a.2⟩
      map_add' := fun a b => Subtype.ext (hE.map_add a.2 b.2)
      map_smul' := fun c a => Subtype.ext (hE.map_smul c a.2) }
    (fun s a t => Subtype.ext (hE.map_mul_mul s.2 a.2 t.2)) (fun i => ⟨b i, hb.mem i⟩)
    (fun i => ⟨star (b i), star_mem (hb.mem i)⟩)
    (fun a => Subtype.ext (by simpa using hb.expansion a.2))
    fun a => Subtype.ext (by simpa using hb.expansion_right hE a.2)

end VonNeumann

end Published2.FrobeniusExtensionTests
