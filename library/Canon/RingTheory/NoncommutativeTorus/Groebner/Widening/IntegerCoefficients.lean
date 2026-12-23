import Canon.RingTheory.NoncommutativeTorus.Groebner
import Mathlib.Algebra.Ring.Int.Field
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.Data.Complex.Basic

namespace QuantumTorus.GroebnerIntegerCoefficients

/-- A nonzero constant `c` of `C_t[l, m]` is its own leading term.

See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered,
pdf p. 6.
Catalogue: qt-def-gr-bner-basis. -/
theorem leadingTerm_algebraMap {k : Type*} [CommRing k] (t : kˣ) (c : k) (hc : c ≠ 0) :
    leadingTerm t (algebraMap k (quantumPlane t) c) = algebraMap k (quantumPlane t) c := by
  have hcoeff : coeff t (algebraMap k (quantumPlane t) c : QuantumTorus k t) =
      Finsupp.single 0 c := by
    simp [coeff]
  have hpc : planeCoeff t (algebraMap k (quantumPlane t) c) = Finsupp.single (0, 0) c := by
    ext e
    change coeff t _ ((e.1 : ℤ), (e.2 : ℤ)) = _
    rw [hcoeff]
    rcases e with ⟨p, q⟩
    by_cases h : p = 0 ∧ q = 0
    · obtain ⟨rfl, rfl⟩ := h
      show (Finsupp.single (0 : ℤ × ℤ) c) 0 = (Finsupp.single ((0, 0) : ℕ × ℕ) c) (0, 0)
      simp
    · rw [Finsupp.single_apply, Finsupp.single_apply, if_neg, if_neg]
      · simpa [Prod.ext_iff, eq_comm] using h
      · simpa [Prod.ext_iff, eq_comm] using h
  have hexp : leadingExp t (algebraMap k (quantumPlane t) c) = ↑(toLex ((0, 0) : ℕ × ℕ)) := by
    simp [leadingExp, hpc, Finsupp.support_single _ hc]
  simp only [leadingTerm, leadingCoeff, hexp, WithBot.unbotD_coe, ofLex_toLex, hpc,
    Finsupp.single_eq_same]
  ext
  simp [monomial, Algebra.algebraMap_eq_smul_one]

/-- Over the coefficient ring `ℤ`, with `t = -1`: `{2, 3}` is a Gröbner basis of the unit ideal of
`C_t[l, m]`, its leading terms `2` and `3` generating `1 = 3 - 2`.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered,
pdf p. 6.
Catalogue: qt-def-gr-bner-basis. -/
theorem isGroebnerBasis_int_top_two_three :
    IsGroebnerBasis (-1 : ℤˣ) ⊤ {2, 3} := by
  have h1 : leadingTerm (-1 : ℤˣ) (1 : quantumPlane (-1 : ℤˣ)) = 1 := by
    simpa using leadingTerm_algebraMap (-1 : ℤˣ) 1 one_ne_zero
  have h2 : leadingTerm (-1 : ℤˣ) (2 : quantumPlane (-1 : ℤˣ)) = 2 := by
    simpa using leadingTerm_algebraMap (-1 : ℤˣ) 2 two_ne_zero
  have h3 : leadingTerm (-1 : ℤˣ) (3 : quantumPlane (-1 : ℤˣ)) = 3 := by
    simpa using leadingTerm_algebraMap (-1 : ℤˣ) 3 three_ne_zero
  have hR : Ideal.span (leadingTerm (-1 : ℤˣ) ''
      ((⊤ : Ideal (quantumPlane (-1 : ℤˣ))) : Set (quantumPlane (-1 : ℤˣ)))) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, Submodule.mem_top, h1⟩)
  refine ⟨fun _ _ => Submodule.mem_top, ?_⟩
  rw [hR, Set.image_pair, h2, h3, Ideal.eq_top_iff_one]
  rw [show (1 : quantumPlane (-1 : ℤˣ)) = 3 - 2 by norm_num]
  exact sub_mem (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp))

/-- Over the coefficient ring `ℤ`, with `t = -1`: `{2}` is not a Gröbner basis of the unit ideal of
`C_t[l, m]`: its leading term `2` generates only elements whose constant coefficient is even.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered,
pdf p. 6.
Catalogue: qt-def-gr-bner-basis. -/
theorem not_isGroebnerBasis_int_top_two :
    ¬ IsGroebnerBasis (-1 : ℤˣ) ⊤ {2} := by
  have h1 : leadingTerm (-1 : ℤˣ) (1 : quantumPlane (-1 : ℤˣ)) = 1 := by
    simpa using leadingTerm_algebraMap (-1 : ℤˣ) 1 one_ne_zero
  have h2 : leadingTerm (-1 : ℤˣ) (2 : quantumPlane (-1 : ℤˣ)) = 2 := by
    simpa using leadingTerm_algebraMap (-1 : ℤˣ) 2 two_ne_zero
  have hR : Ideal.span (leadingTerm (-1 : ℤˣ) ''
      ((⊤ : Ideal (quantumPlane (-1 : ℤˣ))) : Set (quantumPlane (-1 : ℤˣ)))) = ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, Submodule.mem_top, h1⟩)
  rintro ⟨-, h⟩
  rw [hR, Set.image_singleton, h2] at h
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1
    (h ▸ Submodule.mem_top : (1 : quantumPlane (-1 : ℤˣ)) ∈ Ideal.span {2})
  have h0 := congrArg (fun x : quantumPlane (-1 : ℤˣ) =>
    coeff (-1 : ℤˣ) (x : QuantumTorus ℤ (-1 : ℤˣ)) 0) ha
  have hc2 : ((2 : quantumPlane (-1 : ℤˣ)) : QuantumTorus ℤ (-1 : ℤˣ)) =
      algebraMap ℤ (QuantumTorus ℤ (-1 : ℤˣ)) 2 := by
    rw [← map_ofNat (algebraMap ℤ (quantumPlane (-1 : ℤˣ))) 2]
    rfl
  simp only [coeff, Subalgebra.coe_mul, map_mul, Module.End.mul_apply, hc2, AlgHom.commutes,
    Module.algebraMap_end_apply, map_smul, Finsupp.smul_apply, smul_eq_mul, OneMemClass.coe_one,
    map_one, Module.End.one_apply, Finsupp.single_eq_same] at h0
  omega

/-- The coefficient ring `ℤ` of the statements above is not a field (the print's `ℂ` is), and the leading
coefficient `2` of the member `2` is no unit of it.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered,
pdf p. 6.
Catalogue: qt-def-gr-bner-basis. -/
theorem int_not_isField_not_isUnit_two : ¬ IsField ℤ ∧ ¬ IsUnit (2 : ℤ) :=
  ⟨Int.not_isField, by rw [Int.isUnit_iff]; omega⟩

/-- The printed case back: over `ℂ`, for every unit `t`, `{2}` is a Gröbner basis of the unit ideal
of `C_t[l, m]`, its leading term `2` being a unit.
See more: Frohman–Gelca–LoFaro, The A-polynomial from the noncommutative viewpoint, §3.1, unnumbered,
pdf p. 6.
Catalogue: qt-def-gr-bner-basis. -/
theorem isGroebnerBasis_complex_top_two (t : ℂˣ) : IsGroebnerBasis t ⊤ {2} := by
  have h1 : leadingTerm t (1 : quantumPlane t) = 1 := by
    simpa using leadingTerm_algebraMap t 1 one_ne_zero
  have h2 : leadingTerm t (2 : quantumPlane t) = 2 := by
    have h := leadingTerm_algebraMap t 2 two_ne_zero
    rwa [map_ofNat] at h
  have hR : Ideal.span (leadingTerm t '' ((⊤ : Ideal (quantumPlane t)) : Set (quantumPlane t))) =
      ⊤ :=
    (Ideal.eq_top_iff_one _).2 (Ideal.subset_span ⟨1, Submodule.mem_top, h1⟩)
  refine ⟨fun _ _ => Submodule.mem_top, ?_⟩
  rw [hR, Set.image_singleton, h2, Ideal.eq_top_iff_one]
  refine Ideal.mem_span_singleton'.2 ⟨algebraMap ℂ (quantumPlane t) (1 / 2), ?_⟩
  rw [(map_ofNat (algebraMap ℂ (quantumPlane t)) 2).symm, ← map_mul]
  norm_num

end QuantumTorus.GroebnerIntegerCoefficients
