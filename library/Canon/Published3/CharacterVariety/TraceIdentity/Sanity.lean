import Canon.Published3.CharacterVariety.TraceIdentity
import Canon.CharacterVariety.Character
import Canon.Lemmas.CharacterVariety.GroupSkein
import Canon.Lemmas.CharacterVariety.Helling
import Canon.Skein.CharacterVariety.TraceFunction

/-!
# Tests for the trace identity

The trace of a representation in `SL₂` is a trace function, and over the complex numbers there are
no others (Helling). A trace function is a common zero of the relations of the skein algebra of the
group, that is, a homomorphism out of the skein algebra; this algebra is the quotient of the
polynomial ring by the relations. A sum of two characters of the group of integers, the trace of a
representation in `GL₂`, is not a trace function.
-/

namespace Published3.TraceIdentity.Sanity

open CharacterVariety Matrix MvPolynomial

variable {G : Type*} [Group G]

/-- Example. The trace of a representation in `SL₂` of a commutative ring is a trace function. -/
theorem trace_of_representation {R : Type*} [CommRing R] (ρ : G →* SpecialLinearGroup (Fin 2) R) :
    IsTraceFunction fun g => (ρ g).1.trace where
  map_one := by simp
  map_mul_map g h := by
    rw [SpecialLinearGroup.trace_mul_trace_fin_two, map_mul, map_mul, map_inv]

/-- Property (Helling). A complex-valued function is a trace function exactly when it is the trace
of a representation in `SL₂(ℂ)`. -/
theorem complex_trace_function_iff (t : G → ℂ) :
    IsTraceFunction t ↔
      ∃ ρ : G →* SpecialLinearGroup (Fin 2) ℂ, ∀ g, (ρ g).1.trace = t g := by
  constructor
  · intro h
    exact exists_rep_of_traceIdentity t h.map_one fun g k => (h.map_mul_map g k).symm
  · rintro ⟨ρ, hρ⟩
    obtain rfl : (fun g => (ρ g).1.trace) = t := funext hρ
    exact trace_of_representation ρ

/-- Property. The complex-valued trace functions are the points of the set of characters, and the
value of a trace function at `g` is that of the trace function of `g` on this set. -/
theorem isTraceFunction_iff_mem_characterSet (t : G → ℂ) :
    IsTraceFunction t ↔ ∃ χ : CharacterVariety.characterSet G,
      ∀ g, CharacterVariety.traceFunction g χ = t g := by
  rw [complex_trace_function_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    exact ⟨⟨CharacterVariety.character ρ, ρ, rfl⟩, hρ⟩
  · rintro ⟨⟨_, ρ, rfl⟩, hρ⟩
    exact ⟨ρ, hρ⟩

/-- Example. The trace functions on the `SL₂`-character variety, as functions of the elements of the
group, are a trace function with values in its ring of regular functions. -/
theorem isTraceFunction_traceRegularFunction (R : Type*) [CommRing R] :
    IsTraceFunction (Skein.traceRegularFunction R 2 G) where
  map_one := congrArg (Ideal.Quotient.mk _)
    (Subtype.ext (trace_of_representation (Skein.universalRep R 2 G)).map_one)
  map_mul_map g h := congrArg (Ideal.Quotient.mk _)
    (Subtype.ext ((trace_of_representation (Skein.universalRep R 2 G)).map_mul_map g h))

/-- Property. A trace function has the same value at `g` and at `g⁻¹`, and at `g h` and `h g`. -/
theorem map_inv_and_map_mul_comm {R : Type*} [CommRing R] {t : G → R} (h : IsTraceFunction t) :
    (∀ g, t g⁻¹ = t g) ∧ ∀ g k, t (g * k) = t (k * g) := by
  have h1 : ∀ g, t g⁻¹ = t g := fun g => by
    have h2 := h.map_mul_map 1 g
    rw [h.map_one, one_mul, one_mul] at h2
    linear_combination -h2
  refine ⟨h1, fun g k => ?_⟩
  have h2 := h.map_mul_map g k
  have h3 := h.map_mul_map k g
  rw [← h1 (k * g⁻¹), _root_.mul_inv_rev, inv_inv] at h3
  linear_combination h3 - h2

/-- Non-example. On the infinite cyclic group the function `n ↦ 2 ^ n + 1` is the trace of a
representation in `GL₂(ℚ)`, with the eigenvalues `2` and `1` at the generator. It is not a trace
function. -/
theorem not_trace_function :
    ¬ IsTraceFunction fun n : Multiplicative ℤ => (2 : ℚ) ^ n.toAdd + 1 := by
  intro h
  have h1 := h.map_mul_map (Multiplicative.ofAdd 1) (Multiplicative.ofAdd 1)
  norm_num [← ofAdd_add, ← ofAdd_neg] at h1

/-- Property. A function is a trace function exactly when it is a common zero of the relations of
the skein algebra. -/
theorem common_zeros (R : Type*) [CommRing R] (t : G → R) :
    IsTraceFunction t ↔ t 1 = 2 ∧ ∀ g h, eval t (GroupSkein.pairRelation R g h) = 0 := by
  have h1 : ∀ g h, eval t (GroupSkein.pairRelation R g h) = 0 ↔
      t g * t h = t (g * h) + t (g * h⁻¹) := fun g h => by
    simp only [GroupSkein.pairRelation, map_sub, map_mul, eval_X]
    rw [sub_sub, sub_eq_zero]
  exact ⟨fun h => ⟨h.map_one, fun g k => (h1 g k).2 (h.map_mul_map g k)⟩,
    fun h => ⟨h.1, fun g k => (h1 g k).1 (h.2 g k)⟩⟩

/-- Property. The skein algebra of a group is the quotient of the polynomial ring on its elements by
`X 1 - 2` and the relations of all pairs. -/
theorem exists_algEquiv_groupSkeinAlgebra (R : Type*) [CommRing R] :
    ∃ e : (MvPolynomial G R ⧸ Ideal.span (insert (X 1 - 2)
        (Set.range fun p : G × G => GroupSkein.pairRelation R p.1 p.2))) ≃ₐ[R]
          GroupSkeinAlgebra R G,
      ∀ g, e (Ideal.Quotient.mk _ (X g)) = GroupSkeinAlgebra.of R g :=
  ⟨(Ideal.quotientEquivAlgOfEq R rfl).trans (GroupSkeinAlgebra.equivPolyQuotient R G).symm,
    fun g => (AlgEquiv.symm_apply_eq _).2 (GroupSkeinAlgebra.equivPolyQuotient_of R G g).symm⟩

end Published3.TraceIdentity.Sanity
