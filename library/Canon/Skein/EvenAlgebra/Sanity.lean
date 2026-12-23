import Canon.Skein.EvenAlgebra
import Canon.Skein.Even.Sanity
import Canon.Lemmas.Skein.Augmentation
import Canon.Lemmas.Skein.SignAugmentation
import Canon.Lemmas.Skein.TorusEvenCenter

/-!
# Tests for the even skein algebra at a complex parameter

The even skein algebra `K_ζ^ev(F)` is the span of the classes of the even diagrams; it contains
the unit and the scalars.  On the plane it consists of the scalars.  On the punctured plane the
class of the unit circle is an even skein, and on the torus the class of the longitude, a simple
diagram, is not one; for both, `ζ` is a primitive sixth root of unity, `ζ + ζ⁻¹ = 1`.  On the
torus the product of two even diagrams that cross is an even skein, as the source's
Proposition 3.3 (a) says of all products.  At `ζ = -1` the even skein algebra is not zero.

The source uses the even skein algebra at the parameters `ζ = ±1, ±i`.  At these four
parameters the product of the two meridians and the two longitudes of the torus is one and the
same combination of five even diagrams.  At `ζ = -1` the class of the longitude of the torus is
not in the even skein algebra, and on the punctured plane the class of the unit circle is in it
and is not a scalar; there the two linear forms that tell the classes apart take the values
`±(-2) ^ k` on a link with `k` components.  At all four parameters every element of the even
skein algebra of the torus commutes with every skein of the torus.  At `ζ = ±i` the class of the
two meridians of the torus is such a central element and is not a scalar, whereas the class of
the meridian does not commute with the class of the longitude: it is not in the even skein
algebra, which is a proper subspace there too.
-/

namespace Skein.EvenAlgebraSanity

open scoped Manifold ContDiff

open Set Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  (o : Manifold.Orientation I F) (ζ : ℂˣ)

/-! ### The span -/

/-- The even skein algebra is the complex span of the classes of the even diagrams. -/
theorem evenSkeinAlgebra_eq_span [T2Space F] :
    evenSkeinAlgebra o ζ = Submodule.span ℂ (curveClass o ℂ ζ '' {α | IsEvenDiagram α}) :=
  rfl

/-- The even skein algebra is the even skein subspace over the complex numbers. -/
theorem evenSkeinAlgebra_eq_evenSubmodule [T2Space F] : evenSkeinAlgebra o ζ = evenSubmodule o ℂ ζ
    :=
  rfl

/-- The class of an even diagram lies in the even skein algebra. -/
theorem curveClass_mem_evenSkeinAlgebra [T2Space F] {α : Set F} (h : IsEvenDiagram α) :
    curveClass o ℂ ζ α ∈ evenSkeinAlgebra o ζ :=
  EvenSanity.curveClass_mem_evenSubmodule o ℂ ζ h

/-- The unit of the skein algebra, the class of the empty diagram, lies in the even skein
algebra. -/
theorem one_mem_evenSkeinAlgebra [T2Space F] : (1 : SkeinAlgebra o ℂ ζ) ∈ evenSkeinAlgebra o ζ :=
  EvenSanity.one_mem_evenSubmodule o ℂ ζ

/-- The scalars lie in the even skein algebra. -/
theorem algebraMap_mem_evenSkeinAlgebra [T2Space F] (c : ℂ) :
    algebraMap ℂ (SkeinAlgebra o ℂ ζ) c ∈ evenSkeinAlgebra o ζ :=
  EvenSanity.algebraMap_mem_evenSubmodule o ℂ ζ c

/-- The even skein algebra is the least complex subspace containing the classes of the even
diagrams. -/
theorem evenSkeinAlgebra_le_iff [T2Space F] (N : Submodule ℂ (SkeinAlgebra o ℂ ζ)) :
    evenSkeinAlgebra o ζ ≤ N ↔ ∀ α : Set F, IsEvenDiagram α → curveClass o ℂ ζ α ∈ N :=
  EvenSanity.evenSubmodule_le_iff o ℂ ζ N

/-- Every element of the even skein algebra is a combination of classes of simple diagrams. -/
theorem evenSkeinAlgebra_le_span_isMulticurve [T2Space F] :
    evenSkeinAlgebra o ζ ≤ Submodule.span ℂ (curveClass o ℂ ζ '' {α | IsMulticurve α}) :=
  EvenSanity.evenSubmodule_le_span_isMulticurve o ℂ ζ

/-! ### Values -/

/-- The plane has no simple diagram but the empty one; its even skein algebra consists of the
scalars. -/
theorem evenSkeinAlgebra_plane (o : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ) :
    evenSkeinAlgebra o ζ = Submodule.span ℂ {(1 : SkeinAlgebra o ℂ ζ)} :=
  EvenSanity.evenSubmodule_plane ℂ ζ o

/-- There are non-zero complex numbers `ζ` with `ζ + ζ⁻¹ = 1`, the primitive sixth roots of
unity. -/
theorem exists_add_inv_eq_one : ∃ ζ : ℂˣ, (ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ) = 1 := by
  have h3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine ⟨⟨⟨1 / 2, Real.sqrt 3 / 2⟩, ⟨1 / 2, -(Real.sqrt 3 / 2)⟩, ?_, ?_⟩, ?_⟩
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.one_im]
      ring
  · apply Complex.ext
    · simp only [Complex.mul_re, Complex.one_re]
      nlinarith
    · simp only [Complex.mul_im, Complex.one_im]
      ring
  · apply Complex.ext
    · simp only [Units.inv_mk, Complex.add_re, Complex.one_re]
      norm_num
    · simp only [Units.inv_mk, Complex.add_im, Complex.one_im]
      ring

/-- On the punctured plane, at a primitive sixth root of unity `ζ`, the class of the unit
circle lies in the even skein algebra and is not a scalar. -/
theorem curveClass_puncturedPlane_unitCircle
    (o : Manifold.Orientation 𝓘(ℝ, ℂ)
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ))
    (hζ : (ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ) = 1) :
    curveClass o ℂ ζ
        {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} ∈
          evenSkeinAlgebra o ζ ∧
      curveClass o ℂ ζ
        {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} ∉
          Submodule.span ℂ {(1 : SkeinAlgebra o ℂ ζ)} :=
  EvenSanity.curveClass_puncturedPlane_unitCircle ℂ ζ o hζ two_ne_zero

/-- On the punctured plane the even skein algebra is more than the scalars, at some `ζ`. -/
theorem exists_evenSkeinAlgebra_puncturedPlane_ne_span_one
    (o : Manifold.Orientation 𝓘(ℝ, ℂ)
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    ∃ ζ : ℂˣ, evenSkeinAlgebra o ζ ≠ Submodule.span ℂ {(1 : SkeinAlgebra o ℂ ζ)} := by
  obtain ⟨ζ, hζ⟩ := exists_add_inv_eq_one
  exact ⟨ζ, EvenSanity.evenSubmodule_puncturedPlane_ne_span_one ℂ ζ o hζ two_ne_zero⟩

/-- The class of a simple diagram need not lie in the even skein algebra: on the torus the
longitude `{1} × Circle` is a simple diagram, and at a primitive sixth root of unity `ζ` its
class is not in the even skein algebra. -/
theorem curveClass_torus_longitude_notMem_evenSkeinAlgebra
    (hζ : (ζ : ℂ) + ((ζ⁻¹ : ℂˣ) : ℂ) = 1) :
    IsMulticurve {p : Circle × Circle | p.1 = 1} ∧
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.1 = 1} ∉
        evenSkeinAlgebra Surface.torusOrientation ζ :=
  EvenSanity.curveClass_torus_longitude_notMem_evenSubmodule ℂ ζ hζ two_ne_zero

/-- The even skein algebra of the torus is a proper subspace of the skein algebra, at some
`ζ`. -/
theorem exists_evenSkeinAlgebra_torus_ne_top :
    ∃ ζ : ℂˣ, evenSkeinAlgebra Surface.torusOrientation ζ ≠ ⊤ := by
  obtain ⟨ζ, hζ⟩ := exists_add_inv_eq_one
  exact ⟨ζ, fun htop =>
    (curveClass_torus_longitude_notMem_evenSkeinAlgebra ζ hζ).2 (htop ▸ Submodule.mem_top)⟩

/-- An instance of the source's Proposition 3.3 (a), by which the even skein algebra is closed
under the product: on the torus, the class of the two meridians `Circle × {±1}` times the class
of the two longitudes `{±1} × Circle`, two even diagrams that cross four times, lies in the even
skein algebra. -/
theorem curveClass_torus_two_meridians_mul_two_longitudes_mem_evenSkeinAlgebra :
    curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∈
        evenSkeinAlgebra Surface.torusOrientation ζ ∧
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} ∈
        evenSkeinAlgebra Surface.torusOrientation ζ ∧
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
          curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} ∈
        evenSkeinAlgebra Surface.torusOrientation ζ := by
  obtain ⟨⟨hm, hl, -, -⟩, -, h⟩ :=
    EvenSanity.curveClass_torus_two_meridians_mul_two_longitudes_mem_evenSubmodule ℂ ζ
  exact ⟨curveClass_mem_evenSkeinAlgebra _ ζ hm, curveClass_mem_evenSkeinAlgebra _ ζ hl, h⟩

/-- At `ζ = -1` the even skein algebra of a Hausdorff surface is not zero: the unit is not
zero. -/
theorem evenSkeinAlgebra_neg_one_ne_bot [T2Space F] : evenSkeinAlgebra o (-1) ≠ ⊥ := by
  intro h
  have h1 := one_mem_evenSkeinAlgebra o (-1)
  rw [h, Submodule.mem_bot] at h1
  refine SkeinModule.mk_empty_ne_zero_of_algebra (thickenedOrientation o) ℂ (-1) ℂ ?_ h1
  simp only [Units.val_neg, Units.val_one, map_neg, map_one]
  norm_num

/-! ### The parameters `±1` and `±i` -/

/-- At the source's parameters `ζ = ±1, ±i`, where `ζ ^ 4 = 1`, the product in the even skein
algebra of the torus of the class of the two meridians `Circle × {±1}` and the class of the two
longitudes `{±1} × Circle` is `[two diagonals] + [two antidiagonals] + 2 [two meridians] +
2 [two longitudes] - 8`, the same combination of even diagrams at the four parameters. -/
theorem curveClass_torus_two_meridians_mul_two_longitudes_of_pow_four
    (hζ : (ζ : ℂ) ^ 4 = 1) :
    curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} *
        curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} =
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = p.1 ∨ p.2 = -p.1} +
        curveClass Surface.torusOrientation ℂ ζ
          {p : Circle × Circle | p.2 = p.1⁻¹ ∨ p.2 = -p.1⁻¹} +
        (2 : ℂ) • curveClass Surface.torusOrientation ℂ ζ
          {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} +
        (2 : ℂ) • curveClass Surface.torusOrientation ℂ ζ
          {p : Circle × Circle | p.1 = 1 ∨ p.1 = -1} -
        (8 : ℂ) • (1 : SkeinAlgebra Surface.torusOrientation ℂ ζ) := by
  obtain ⟨-, h, -⟩ :=
    EvenSanity.curveClass_torus_two_meridians_mul_two_longitudes_mem_evenSubmodule ℂ ζ
  have hinv : ((ζ⁻¹ : ℂˣ) : ℂ) ^ 4 = 1 := by
    rw [← Units.val_pow_eq_pow_val, inv_pow, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      hζ, inv_one]
  rw [h, hζ, hinv, one_smul, one_smul]
  norm_num

/-- The powers of `-1 + (-1)⁻¹ = -2` and their doubles are not zero in the complex numbers. -/
theorem two_mul_neg_one_add_inv_pow_ne_zero (k : ℕ) :
    (2 : ℂ) * ((((-1 : ℂˣ) : ℂˣ) : ℂ) + (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)) ^ k ≠ 0 := by
  have h : (((-1 : ℂˣ) : ℂˣ) : ℂ) + (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ) = -2 := by
    rw [inv_neg_one, Units.val_neg, Units.val_one]
    norm_num
  rw [h]
  exact mul_ne_zero two_ne_zero (pow_ne_zero _ (by norm_num))

/-- At `ζ = -1` the class of the longitude `{1} × Circle` of the torus, a simple diagram, does
not lie in the even skein algebra, which is therefore a proper subspace of the skein algebra:
the longitude meets the meridian once. -/
theorem curveClass_torus_longitude_notMem_evenSkeinAlgebra_neg_one :
    curveClass Surface.torusOrientation ℂ (-1) {p : Circle × Circle | p.1 = 1} ∉
        evenSkeinAlgebra Surface.torusOrientation (-1) ∧
      evenSkeinAlgebra Surface.torusOrientation (-1) ≠ ⊤ := by
  have h : curveClass Surface.torusOrientation ℂ (-1) {p : Circle × Circle | p.1 = 1} ∉
      evenSkeinAlgebra Surface.torusOrientation (-1) :=
    TorusEven.curveClass_longitude_notMem_evenSubmodule_of_pow_three (-1 : ℂˣ)
      (by rw [Units.val_neg, Units.val_one]; norm_num) two_mul_neg_one_add_inv_pow_ne_zero
  exact ⟨h, fun htop => h (htop ▸ Submodule.mem_top)⟩

/-- The unit circle of the punctured plane is an even diagram: every simple closed curve can be
pushed off it. -/
theorem isEvenDiagram_puncturedPlane_unitCircle :
    IsEvenDiagram
      {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} := by
  let e : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) ≃ₜ {z : ℂ // z ≠ 0} :=
    Homeomorph.subtype (Homeomorph.refl ℂ) fun _ => Iff.rfl
  have h := EvenSanity.isEvenDiagram_image_homeomorph e.symm
    EvenSanity.isEvenDiagram_punctured_plane_unit_circle
  have key : e.symm '' {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} =
      {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact hw
    · intro hz
      exact ⟨e z, hz, e.symm_apply_apply z⟩
  rwa [key] at h

/-- At `ζ = -1`, on the punctured plane, the class of the unit circle lies in the even skein
algebra and is not a scalar; so the even skein algebra is more than the scalars there. -/
theorem curveClass_puncturedPlane_unitCircle_neg_one
    (o : Manifold.Orientation 𝓘(ℝ, ℂ)
      (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ)) :
    curveClass o ℂ (-1)
        {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} ∈
          evenSkeinAlgebra o (-1) ∧
      curveClass o ℂ (-1)
        {z : (⟨{0}ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens ℂ) | ‖(z : ℂ)‖ = 1} ∉
          Submodule.span ℂ {(1 : SkeinAlgebra o ℂ (-1))} ∧
      evenSkeinAlgebra o (-1) ≠ Submodule.span ℂ {(1 : SkeinAlgebra o ℂ (-1))} := by
  have hmem := curveClass_mem_evenSkeinAlgebra o (-1) isEvenDiagram_puncturedPlane_unitCircle
  have hnot := Surface.PuncturedPlane.curveClass_unitCircle_notMem_span_one_of_pow_three
    (-1 : ℂˣ) o (by rw [Units.val_neg, Units.val_one]; norm_num)
    two_mul_neg_one_add_inv_pow_ne_zero
  exact ⟨hmem, hnot, fun h => hnot (h ▸ hmem)⟩

/-- At the source's parameters `ζ = ±1, ±i`, where `ζ ^ 4 = 1`, the even skein algebra of the
torus lies in the centre of the skein algebra of the torus: each of its elements commutes with
every skein. -/
theorem mul_comm_of_mem_evenSkeinAlgebra_torus_of_pow_four (hζ : (ζ : ℂ) ^ 4 = 1)
    {x : SkeinAlgebra Surface.torusOrientation ℂ ζ}
    (hx : x ∈ evenSkeinAlgebra Surface.torusOrientation ζ)
    (y : SkeinAlgebra Surface.torusOrientation ℂ ζ) : x * y = y * x := by
  have hc := evenSubmodule_torus_le_center ℂ ζ hζ (isUnit_iff_ne_zero.2 two_ne_zero) hx
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff] at hc
  exact (hc y).symm

/-- At `ζ = ±i`, where `ζ ^ 2 = -1`, the class of the two meridians `Circle × {±1}` of the
torus lies in the even skein algebra, commutes with every element of the skein algebra of the
torus, and is not a scalar. -/
theorem curveClass_torus_two_meridians_central_of_sq_eq_neg_one (hζ : (ζ : ℂ) ^ 2 = -1) :
    curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∈
        evenSkeinAlgebra Surface.torusOrientation ζ ∧
      (∀ y : SkeinAlgebra Surface.torusOrientation ℂ ζ,
        curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} * y =
          y * curveClass Surface.torusOrientation ℂ ζ
            {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1}) ∧
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1 ∨ p.2 = -1} ∉
        Submodule.span ℂ {(1 : SkeinAlgebra Surface.torusOrientation ℂ ζ)} := by
  have h4 : (ζ : ℂ) ^ 4 = 1 := by
    have e : (ζ : ℂ) ^ 4 = ((ζ : ℂ) ^ 2) ^ 2 := by ring
    rw [e, hζ]
    norm_num
  have hmem := (curveClass_torus_two_meridians_mul_two_longitudes_mem_evenSkeinAlgebra ζ).1
  exact ⟨hmem, mul_comm_of_mem_evenSkeinAlgebra_torus_of_pow_four ζ h4 hmem,
    curveClass_torus_two_meridians_notMem_span_one ℂ ζ⟩

/-- At `ζ = ±i` the class of the meridian `Circle × {1}` of the torus, a simple diagram that is
not even, does not commute with the class of the longitude `{1} × Circle`.  So it does not lie
in the even skein algebra, which is a proper subspace of the skein algebra. -/
theorem curveClass_torus_meridian_notMem_evenSkeinAlgebra_of_sq_eq_neg_one
    (hζ : (ζ : ℂ) ^ 2 = -1) :
    ¬ IsEvenDiagram {p : Circle × Circle | p.2 = 1} ∧
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1} *
          curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.1 = 1} ≠
        curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.1 = 1} *
          curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1} ∧
      curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1} ∉
        evenSkeinAlgebra Surface.torusOrientation ζ ∧
      evenSkeinAlgebra Surface.torusOrientation ζ ≠ ⊤ := by
  have h2 : (ζ : ℂ) ^ 2 ≠ 1 := by
    rw [hζ]
    norm_num
  have h4 : (ζ : ℂ) ^ 4 = 1 := by
    have e : (ζ : ℂ) ^ 4 = ((ζ : ℂ) ^ 2) ^ 2 := by ring
    rw [e, hζ]
    norm_num
  have hne := curveClass_torus_meridian_mul_longitude_ne ℂ ζ h2
  have hnot : curveClass Surface.torusOrientation ℂ ζ {p : Circle × Circle | p.2 = 1} ∉
      evenSkeinAlgebra Surface.torusOrientation ζ :=
    fun h => hne (mul_comm_of_mem_evenSkeinAlgebra_torus_of_pow_four ζ h4 h _)
  exact ⟨Surface.EvenSanity.not_isEvenDiagram_torus_meridian, hne, hnot,
    fun htop => hnot (htop ▸ Submodule.mem_top)⟩

end Skein.EvenAlgebraSanity
