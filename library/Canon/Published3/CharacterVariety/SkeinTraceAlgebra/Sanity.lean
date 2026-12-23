import Canon.Lemmas.Links3.CharacterVariety.AbelianBrumfielHilden
import Canon.Lemmas.Links3.CharacterVariety.SkeinClass
import Canon.Published3.CharacterVariety.SkeinTraceAlgebra

/-!
# Tests for the map from the skein algebra of a group to the trace algebra

The map on the classes, its uniqueness, the theorem of Przytycki and Sikora (it is onto, and
one-to-one unless `2` is a zero divisor), their example of a map that is not one-to-one, the
characters of representations, a group for which there is no such map to the group algebra itself,
and abelian groups.
-/

namespace Published3.CharacterVariety.SkeinTraceAlgebraSanity

open _root_.CharacterVariety Skein GroupSkeinAlgebra

section

variable (R : Type*) [CommRing R] {G : Type*} [Group G]

/-- The map sends the class of `g` to `[g] + [g⁻¹]`. -/
theorem skeinToTraceAlgebra_of (g : G) : (skeinToTraceAlgebra R G (of R g) : BrumfielHilden R G) =
    BrumfielHilden.of R G g + BrumfielHilden.of R G g⁻¹ :=
  congrArg Subtype.val (lift_of _ _ _ _ g)

/-- It is the only homomorphism of algebras with these values. -/
theorem eq_skeinToTraceAlgebra
    (f : GroupSkeinAlgebra R G →ₐ[R] BrumfielHilden.traceSubalgebra R G)
    (hf : ∀ g : G, (f (of R g) : BrumfielHilden R G) =
      BrumfielHilden.of R G g + BrumfielHilden.of R G g⁻¹) : f = skeinToTraceAlgebra R G :=
  algHom_ext fun g => Subtype.ext ((hf g).trans (skeinToTraceAlgebra_of R g).symm)

/-- The map is onto. -/
theorem skeinToTraceAlgebra_surjective : Function.Surjective (skeinToTraceAlgebra R G) := by
  rintro ⟨y, hy⟩
  have h : BrumfielHilden.traceSubalgebra R G ≤
      ((BrumfielHilden.traceSubalgebra R G).val.comp (skeinToTraceAlgebra R G)).range :=
    Algebra.adjoin_le fun _ ⟨g, hg⟩ => ⟨of R g, (skeinToTraceAlgebra_of R g).trans hg⟩
  obtain ⟨x, hx⟩ := h hy
  exact ⟨x, Subtype.ext hx⟩

/-- An element of the algebra of Brumfiel and Hilden is a combination of elements of the group. -/
private theorem induction_of {P : BrumfielHilden R G → Prop} (h0 : P 0)
    (ha : ∀ x y, P x → P y → P (x + y)) (ho : ∀ (r : R) (g : G), P (r • BrumfielHilden.of R G g))
    (x : BrumfielHilden R G) : P x := by
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective R (brumfielHildenRel R G) x
  induction a using MonoidAlgebra.induction_linear with
  | zero => rwa [map_zero]
  | add a b hx hy => rw [map_add]; exact ha _ _ hx hy
  | single g r =>
    have h := ho r g
    have e : MonoidAlgebra.single g r = r • MonoidAlgebra.of R G g := by
      rw [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [e, map_smul]
    exact h

/-- The map is an isomorphism if `2` is not a zero divisor in the skein algebra. -/
theorem skeinToTraceAlgebra_bijective (h2 : ∀ x : GroupSkeinAlgebra R G, 2 * x = 0 → x = 0) :
    Function.Bijective (skeinToTraceAlgebra R G) := by
  obtain ⟨θ, hθ⟩ := BrumfielHilden.exists_skeinClass R (G := G)
  have key (x : GroupSkeinAlgebra R G) (hx : x ∈ Algebra.adjoin R (Set.range (of R))) :
      ∀ y, θ (skeinToTraceAlgebra R G x * y) = x * θ y := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨g, rfl⟩ := hx
      refine induction_of R (by simp) (fun y z hy hz => by
        rw [mul_add, map_add, map_add, hy, hz, mul_add]) fun r h => ?_
      rw [skeinToTraceAlgebra_of, mul_smul_comm, map_smul, map_smul, mul_smul_comm, add_mul,
        ← map_mul, ← map_mul, map_add, hθ, hθ, hθ, of_mul_of, ← of_inv (g⁻¹ * h),
        _root_.mul_inv_rev, inv_inv, of_mul_comm h⁻¹]
    | algebraMap r =>
      intro y
      rw [AlgHom.commutes, Subalgebra.coe_algebraMap, ← Algebra.smul_def, ← Algebra.smul_def,
        map_smul]
    | add x y _ _ hx hy =>
      intro z
      rw [map_add, Subalgebra.coe_add, add_mul, map_add, hx, hy, add_mul]
    | mul x y _ _ hx hy =>
      intro z
      rw [map_mul (skeinToTraceAlgebra R G), Subalgebra.coe_mul, mul_assoc, hx, hy, mul_assoc]
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => h2 x ?_, skeinToTraceAlgebra_surjective R⟩
  have h := key x (by rw [adjoin_range_of]; trivial) (BrumfielHilden.of R G 1)
  rw [hx, hθ, of_one, mul_comm] at h
  rw [← h, Subalgebra.coe_zero, zero_mul, map_zero]

/-- A representation `ρ` of the group in `SL₂` extends to the algebra of Brumfiel and Hilden. The
extension sends the image of the class `[g]` to the scalar matrix with the entry `tr (ρ g)`. -/
theorem exists_algHom_matrix (ρ : G →* Matrix.SpecialLinearGroup (Fin 2) R) :
    ∃ f : BrumfielHilden R G →ₐ[R] Matrix (Fin 2) (Fin 2) R,
      (∀ g, f (BrumfielHilden.of R G g) = ρ g) ∧
        ∀ x, f (skeinToTraceAlgebra R G x) = algebraMap R _ (traceHom ρ x) := by
  have key (g : G) : (ρ g : Matrix (Fin 2) (Fin 2) R) + (ρ g⁻¹ : Matrix (Fin 2) (Fin 2) R) =
      algebraMap R _ (Matrix.trace (ρ g : Matrix (Fin 2) (Fin 2) R)) := by
    rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, Matrix.trace_fin_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.algebraMap_matrix_apply, add_comm]
  let F := MonoidAlgebra.lift R (Matrix (Fin 2) (Fin 2) R) G
    (Matrix.SpecialLinearGroup.coeMonoidHom.comp ρ)
  have hF (g : G) : F (MonoidAlgebra.of R G g) = ρ g := MonoidAlgebra.lift_of _ g
  let f : BrumfielHilden R G →ₐ[R] Matrix (Fin 2) (Fin 2) R := RingQuot.liftAlgHom R
    ⟨F, fun _ _ ⟨g, h, hx, hy⟩ => by
      rw [hx, hy, map_mul, map_mul, map_add, hF, hF, hF, key, Algebra.commutes]⟩
  have hf (g : G) : f (BrumfielHilden.of R G g) = ρ g :=
    (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (hF g)
  refine ⟨f, hf, DFunLike.congr_fun (f := f.comp ((BrumfielHilden.traceSubalgebra R G).val.comp
    (skeinToTraceAlgebra R G))) (g := (Algebra.ofId R _).comp (traceHom ρ))
    (algHom_ext fun g => ?_)⟩
  refine (congrArg f (skeinToTraceAlgebra_of R g)).trans ?_
  rw [map_add, hf, hf, key, AlgHom.comp_apply, traceHom_of]
  rfl

/-- For an abelian group the algebra of Brumfiel and Hilden is the group algebra, and there the map
sends the class of `a` to `a + a⁻¹`. -/
theorem groupAlgebraEquiv_skeinToTraceAlgebra {A : Type*} [CommGroup A] (a : A) :
    Links.BrumfielHilden.groupAlgebraEquiv R A (skeinToTraceAlgebra R A (of R a)) =
      MonoidAlgebra.single a 1 + MonoidAlgebra.single a⁻¹ 1 := by
  rw [skeinToTraceAlgebra_of, map_add, Links.BrumfielHilden.groupAlgebraEquiv_of,
    Links.BrumfielHilden.groupAlgebraEquiv_of, MonoidAlgebra.of_apply, MonoidAlgebra.of_apply]

end

/-- The group algebra itself would not do as the target: for the permutations of three letters no
homomorphism of algebras from the skein algebra to the group algebra sends every class `[g]` to
`g + g⁻¹`. -/
theorem not_exists_algHom_monoidAlgebra :
    ¬ ∃ f : GroupSkeinAlgebra ℤ (Equiv.Perm (Fin 3)) →ₐ[ℤ] MonoidAlgebra ℤ (Equiv.Perm (Fin 3)),
      ∀ g, f (of ℤ g) = MonoidAlgebra.single g 1 + MonoidAlgebra.single g⁻¹ 1 := by
  rintro ⟨f, hf⟩
  have h := congrArg f (mul_comm (of ℤ (Equiv.swap (0 : Fin 3) 1)) (of ℤ (Equiv.swap 1 2)))
  rw [map_mul, map_mul, hf, hf, Equiv.swap_inv, Equiv.swap_inv, ← MonoidAlgebra.single_add,
    ← MonoidAlgebra.single_add, MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single]
    at h
  have h1 := congrArg (fun x => x.coeff (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)) h
  simp only [MonoidAlgebra.coeff_single, Finsupp.single_apply] at h1
  revert h1
  decide

/-- The source's example of a map that is not one-to-one: for the group of order two over the field
with two elements, the class of the generator is not zero and goes to zero. The trace algebra
consists of the constants. -/
theorem skeinToTraceAlgebra_zmod_two :
    of (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 0 ∧
      skeinToTraceAlgebra (ZMod 2) (Multiplicative (ZMod 2))
        (of (ZMod 2) (Multiplicative.ofAdd (1 : ZMod 2))) = 0 ∧
      BrumfielHilden.traceSubalgebra (ZMod 2) (Multiplicative (ZMod 2)) = ⊥ := by
  have h (a : Multiplicative (ZMod 2)) : BrumfielHilden.of (ZMod 2) _ a +
      BrumfielHilden.of (ZMod 2) _ a⁻¹ = 0 := by
    have h1 : a⁻¹ = a := by revert a; decide
    have h2 : (1 + 1 : ZMod 2) = 0 := by decide
    rw [h1, ← one_smul (ZMod 2) (BrumfielHilden.of (ZMod 2) _ a), ← add_smul, h2, zero_smul]
  exact ⟨of_gen_zmod_two_ne_zero, Subtype.ext ((skeinToTraceAlgebra_of _ _).trans (h _)),
    eq_bot_iff.2 (Algebra.adjoin_le fun _ ⟨a, ha⟩ => (ha.symm.trans (h a)).symm ▸ zero_mem _)⟩

end Published3.CharacterVariety.SkeinTraceAlgebraSanity
