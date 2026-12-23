/-
Tests for the skein module at a non-zero complex number.
-/
import Canon.Skein.SkeinModuleAt
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.Bracket.Free

/-!
# Tests for `Skein.SkeinModuleAt`

* The action: the variable `t` acts on `S_ξ(M)` as the multiplication by `ξ`, its inverse as the
  multiplication by `ξ⁻¹`, and a Laurent polynomial as its value at `ξ`.
* The relations at `ξ`: the classes of framed links satisfy the skein relation, the trivial
  component relation and the framing relation with `ξ` in the place of `A`.
* The link with the skein module with complex coefficients: `S_ξ(M)` is the Kauffman bracket
  skein module of `M` over `ℂ` at `A = ξ`, by an isomorphism of complex vector spaces which is
  the identity on framed links.
* Euclidean space: `S_ξ(ℝ³)` is a line, on which the class of a framed link is its Kauffman
  bracket at `ξ` times the class of the empty link, with the values of a trivial framed knot at
  `ξ = 1` and at the root of unity `ξ = √-1`; the class of the empty link is not zero; `t` does
  not act as another number; the skein module over `ℂ[t, t⁻¹]` is not itself the skein module at
  `ξ`.
* The 3-sphere: `S_ξ(S³)` is a line as well.
-/

namespace Skein.SkeinModuleAt

open scoped Manifold ContDiff LaurentPolynomial
open LaurentPolynomial

noncomputable section

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The quotient map onto the skein module at `ξ` is surjective: every element of `S_ξ(M)` is the
class of an element of the skein module over `ℂ[t, t⁻¹]`. -/
theorem mkQ_surjective (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    Function.Surjective (mkQ o ξ) :=
  Submodule.mkQ_surjective _

/-- The kernel of the quotient map onto `S_ξ(M)` is the set of the products `(t - ξ) y`. -/
theorem mkQ_eq_zero_iff (o : Manifold.Orientation I M) (ξ : ℂˣ)
    (x : SkeinModule o ℂ[T;T⁻¹] laurentVariable) :
    mkQ o ξ x = 0 ↔ ∃ y : SkeinModule o ℂ[T;T⁻¹] laurentVariable, (T 1 - C (ξ : ℂ)) • y = x :=
  (Submodule.Quotient.mk_eq_zero (specializationSubmodule o ξ) (x := x)).trans Iff.rfl

/-- A complex number acts on `S_ξ(M)` as the constant Laurent polynomial with that value. -/
theorem complex_smul (o : Manifold.Orientation I M) (ξ : ℂˣ) (c : ℂ) (x : SkeinModuleAt o ξ) :
    c • x = (C c : ℂ[T;T⁻¹]) • x :=
  (algebraMap_smul ℂ[T;T⁻¹] c x).symm

/-- **The variable `t` acts on `S_ξ(M)` as the multiplication by `ξ`.** -/
theorem T_smul (o : Manifold.Orientation I M) (ξ : ℂˣ) (x : SkeinModuleAt o ξ) :
    (T 1 : ℂ[T;T⁻¹]) • x = (ξ : ℂ) • x := by
  obtain ⟨y, rfl⟩ := mkQ_surjective o ξ x
  rw [complex_smul, ← sub_eq_zero, ← sub_smul, ← map_smul, mkQ_eq_zero_iff]
  exact ⟨y, rfl⟩

/-- The inverse `t⁻¹` of the variable acts on `S_ξ(M)` as the multiplication by `ξ⁻¹`. -/
theorem T_neg_smul (o : Manifold.Orientation I M) (ξ : ℂˣ) (x : SkeinModuleAt o ξ) :
    (T (-1) : ℂ[T;T⁻¹]) • x = ((ξ⁻¹ : ℂˣ) : ℂ) • x := by
  have h : (T 1 : ℂ[T;T⁻¹]) • (((ξ⁻¹ : ℂˣ) : ℂ) • (T (-1) : ℂ[T;T⁻¹]) • x) = (T (-1) : ℂ[T;T⁻¹]) • x := by
    rw [T_smul, smul_smul, Units.mul_inv, one_smul]
  rw [← h, complex_smul, complex_smul, smul_comm (T 1) (C _), smul_smul (T 1), ← T_add,
    add_neg_cancel, T_zero, one_smul]

/-- **A Laurent polynomial acts on `S_ξ(M)` as the multiplication by its value at `t = ξ`.** -/
theorem laurent_smul (o : Manifold.Orientation I M) (ξ : ℂˣ) (p : ℂ[T;T⁻¹])
    (x : SkeinModuleAt o ξ) : p • x = eval₂ (RingHom.id ℂ) ξ p • x := by
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [add_smul, hp, hq, map_add, add_smul]
  | C_mul_T n a =>
    rw [eval₂_C_mul_T, RingHom.id_apply, mul_smul, mul_smul, ← complex_smul]
    congr 1
    induction n using Int.induction_on with
    | zero => rw [T_zero, one_smul, zpow_zero, Units.val_one, one_smul]
    | succ n ih =>
      rw [T_add, mul_comm, mul_smul, ih, zpow_add, zpow_one, Units.val_mul, mul_smul]
      rw [complex_smul, complex_smul, smul_comm (T 1) (C _), ← complex_smul, ← complex_smul,
        T_smul]
    | pred n ih =>
      rw [sub_eq_add_neg, T_add, mul_comm, mul_smul, ih, zpow_add, zpow_neg_one, Units.val_mul,
        mul_smul]
      rw [complex_smul, complex_smul, smul_comm (T (-1)) (C _), ← complex_smul, ← complex_smul,
        T_neg_smul]

/-- The value at `t = ξ` of the variable `t`, as a unit of `ℂ[t, t⁻¹]`, is `ξ`. -/
theorem eval₂_laurentVariable (ξ : ℂˣ) :
    eval₂ (RingHom.id ℂ) ξ (laurentVariable : ℂ[T;T⁻¹]) = (ξ : ℂ) := by
  change eval₂ (RingHom.id ℂ) ξ (T 1) = _
  rw [eval₂_T, zpow_one]

/-- The value at `t = ξ` of the inverse of the variable `t` is `ξ⁻¹`. -/
theorem eval₂_laurentVariable_inv (ξ : ℂˣ) :
    eval₂ (RingHom.id ℂ) ξ ((laurentVariable⁻¹ : ℂ[T;T⁻¹]ˣ) : ℂ[T;T⁻¹]) = ((ξ⁻¹ : ℂˣ) : ℂ) := by
  change eval₂ (RingHom.id ℂ) ξ (T (-1)) = _
  rw [eval₂_T, zpow_neg_one]

/-- The classes of framed links span `S_ξ(M)` as a complex vector space. -/
theorem span_range_mkQ_mk [T2Space M] (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    Submodule.span ℂ (Set.range fun L : FramedLink I M =>
      mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L)) = ⊤ := by
  rw [eq_top_iff]
  rintro x -
  obtain ⟨y, rfl⟩ := mkQ_surjective o ξ x
  induction y using SkeinModule.induction_on with
  | hmk L => exact Submodule.subset_span ⟨L, rfl⟩
  | hadd y z hy hz =>
    rw [map_add]
    exact Submodule.add_mem _ hy hz
  | hsmul r y hy =>
    rw [map_smul, laurent_smul]
    exact Submodule.smul_mem _ _ hy

/-- **The skein relation at `ξ`.**  For a skein triple `(L₊, L₀, L∞)` the classes in `S_ξ(M)`
satisfy `[L₊] = ξ [L₀] + ξ⁻¹ [L∞]`. -/
theorem mkQ_skeinTriple (o : Manifold.Orientation I M) (ξ : ℂˣ) {Lp L0 Li : FramedLink I M}
    (h : IsSkeinTriple o Lp L0 Li) :
    mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable Lp) =
      (ξ : ℂ) • mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L0) +
        ((ξ⁻¹ : ℂˣ) : ℂ) • mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable Li) := by
  rw [SkeinModule.mk_skeinTriple o ℂ[T;T⁻¹] laurentVariable h, map_add, map_smul, map_smul,
    laurent_smul, laurent_smul o ξ (laurentVariable⁻¹ : ℂ[T;T⁻¹]ˣ), eval₂_laurentVariable,
    eval₂_laurentVariable_inv]

/-- **The trivial component relation at `ξ`.**  If `L'` is the union of `L` and a trivial framed
knot, then `[L'] = -(ξ² + ξ⁻²) [L]` in `S_ξ(M)`. -/
theorem mkQ_trivialUnion (o : Manifold.Orientation I M) (ξ : ℂˣ) {L L' : FramedLink I M}
    (h : IsTrivialUnion o L L') :
    mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L') =
      -(((ξ : ℂ) * ξ + ((ξ⁻¹ : ℂˣ) : ℂ) * ((ξ⁻¹ : ℂˣ) : ℂ)) •
        mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L)) := by
  rw [SkeinModule.mk_trivialUnion o ℂ[T;T⁻¹] laurentVariable h, map_neg, map_smul, laurent_smul,
    map_add, map_mul, map_mul, eval₂_laurentVariable, eval₂_laurentVariable_inv]

/-- **The framing relation at `ξ`.**  If `L'` is `L` with one positive twist of the framing, then
`[L'] = -ξ³ [L]` in `S_ξ(M)`. -/
theorem mkQ_framingTwist [T2Space M] (o : Manifold.Orientation I M) (ξ : ℂˣ)
    {L L' : FramedLink I M} (h : IsFramingTwist o L L') :
    mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L') =
      -((ξ : ℂ) ^ 3 • mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L)) := by
  rw [SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o ℂ[T;T⁻¹] laurentVariable h,
    map_neg, map_smul, laurent_smul, map_pow, eval₂_laurentVariable]

/-- **The skein module at `ξ` is the Kauffman bracket skein module with complex coefficients at
`A = ξ`.**  There is an isomorphism of complex vector spaces from `S_ξ(M)` onto the skein module
of `M` over `ℂ` at `ξ` which sends the class of every framed link to the class of the same
framed link. -/
theorem exists_linearEquiv_skeinModule [T2Space M] (o : Manifold.Orientation I M) (ξ : ℂˣ) :
    ∃ e : SkeinModuleAt o ξ ≃ₗ[ℂ] SkeinModule o ℂ ξ, ∀ L : FramedLink I M,
      e (mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L)) = SkeinModule.mk o ℂ ξ L := by
  let _ : Module ℂ[T;T⁻¹] (SkeinModule o ℂ ξ) :=
    Module.compHom (SkeinModule o ℂ ξ) (eval₂ (RingHom.id ℂ) ξ)
  have hsm : ∀ (p : ℂ[T;T⁻¹]) (n : SkeinModule o ℂ ξ), p • n = eval₂ (RingHom.id ℂ) ξ p • n :=
    fun _ _ => rfl
  have hT := eval₂_laurentVariable ξ
  have hT' := eval₂_laurentVariable_inv ξ
  let F : SkeinModule o ℂ[T;T⁻¹] laurentVariable →ₗ[ℂ[T;T⁻¹]] SkeinModule o ℂ ξ :=
    SkeinModule.lift o ℂ[T;T⁻¹] laurentVariable (fun L => SkeinModule.mk o ℂ ξ L)
      (fun L L' h => SkeinModule.mk_eq_of_isotopic o ℂ ξ h)
      (fun Lp L0 Li h => by
        rw [hsm, hsm, hT, hT']
        exact SkeinModule.mk_skeinTriple o ℂ ξ h)
      (fun L L' h => by
        rw [hsm, map_add, map_mul, map_mul, hT, hT']
        exact SkeinModule.mk_trivialUnion o ℂ ξ h)
  have hF : ∀ L, F (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L) = SkeinModule.mk o ℂ ξ L :=
    fun L => SkeinModule.lift_mk o ℂ[T;T⁻¹] laurentVariable _ _ _ _ L
  have hker : specializationSubmodule o ξ ≤ LinearMap.ker F := by
    rintro _ ⟨y, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.lsmul_apply, map_smul, hsm, map_sub, eval₂_T, eval₂_C,
      zpow_one, RingHom.id_apply, sub_self, zero_smul]
  let f₀ : SkeinModuleAt o ξ →ₗ[ℂ[T;T⁻¹]] SkeinModule o ℂ ξ :=
    (specializationSubmodule o ξ).liftQ F hker
  have hf₀ : ∀ y, f₀ (mkQ o ξ y) = F y := fun y => Submodule.liftQ_apply _ _ _
  let f : SkeinModuleAt o ξ →ₗ[ℂ] SkeinModule o ℂ ξ :=
    { toFun := f₀
      map_add' := f₀.map_add
      map_smul' := fun c x => by
        rw [complex_smul, map_smul, hsm, eval₂_C] }
  have hf : ∀ x, f x = f₀ x := fun _ => rfl
  let g : SkeinModule o ℂ ξ →ₗ[ℂ] SkeinModuleAt o ξ :=
    SkeinModule.lift o ℂ ξ (fun L => mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L))
      (fun L L' h => by rw [SkeinModule.mk_eq_of_isotopic o ℂ[T;T⁻¹] laurentVariable h])
      (fun Lp L0 Li h => mkQ_skeinTriple o ξ h)
      (fun L L' h => mkQ_trivialUnion o ξ h)
  have hg : ∀ L, g (SkeinModule.mk o ℂ ξ L) =
      mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable L) :=
    fun L => SkeinModule.lift_mk o ℂ ξ _ _ _ _ L
  refine ⟨LinearEquiv.ofLinearMap f g ?_ ?_, fun L => ?_⟩
  · refine SkeinModule.hom_ext o ℂ ξ fun L => ?_
    rw [LinearMap.comp_apply, hg, hf, hf₀, hF, LinearMap.id_apply]
  · refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := mkQ_surjective o ξ x
    rw [LinearMap.comp_apply, LinearMap.id_apply, hf, hf₀]
    induction y using SkeinModule.induction_on with
    | hmk L => rw [hF, hg]
    | hadd y z hy hz => rw [map_add, map_add, hy, hz, map_add]
    | hsmul r y hy => rw [map_smul, hsm, map_smul, hy, map_smul, laurent_smul]
  · change f _ = _
    rw [hf, hf₀, hF]

end General

/-! ### Euclidean space and the 3-sphere -/

section Euclidean

/-- **The skein module of `ℝ³` at `ξ` is a line.**  There is an isomorphism of complex vector
spaces from `S_ξ(ℝ³)` onto `ℂ` which sends the class of every framed link to its Kauffman bracket
at `A = ξ`. -/
theorem exists_linearEquiv_euclidean (ξ : ℂˣ) :
    ∃ e : SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ ≃ₗ[ℂ] ℂ,
      ∀ L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
        e (mkQ (Manifold.Orientation.euclidean 3) ξ
          (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L)) =
            L.bracket ξ := by
  obtain ⟨e, he⟩ := exists_linearEquiv_skeinModule (Manifold.Orientation.euclidean 3) ξ
  exact ⟨e.trans (SkeinModule.bracketEquiv ξ), fun L => by
    rw [LinearEquiv.trans_apply, he, SkeinModule.bracketEquiv_mk]⟩

/-- The skein module of `ℝ³` at `ξ` has dimension one. -/
theorem finrank_euclidean (ξ : ℂˣ) :
    Module.finrank ℂ (SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ) = 1 := by
  obtain ⟨e, -⟩ := exists_linearEquiv_euclidean ξ
  rw [e.finrank_eq, Module.finrank_self]

/-- In the skein module of `ℝ³` at `ξ` the class of a framed link is its Kauffman bracket at
`A = ξ` times the class of the empty link. -/
theorem mkQ_mk_euclidean (ξ : ℂˣ) (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :
    mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L) =
      (L.bracket ξ : ℂ) • mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_euclidean ξ
  apply e.injective
  rw [map_smul, he, he, FramedLink.bracket_empty, smul_eq_mul, mul_one]

/-- The class of the empty link in the skein module of `ℝ³` at `ξ` is not zero: the quotient by
`(t - ξ)` does not kill the skein module. -/
theorem mkQ_empty_ne_zero_euclidean (ξ : ℂˣ) :
    mkQ (Manifold.Orientation.euclidean 3) ξ
      (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) ≠ 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_euclidean ξ
  intro h
  have h1 := he ∅
  rw [h, map_zero, FramedLink.bracket_empty] at h1
  exact zero_ne_one h1

/-- On the skein module of `ℝ³` at `ξ` the variable `t` acts as the multiplication by `ξ`. -/
theorem T_smul_euclidean (ξ : ℂˣ) (x : SkeinModuleAt (Manifold.Orientation.euclidean 3) ξ) :
    (T 1 : ℂ[T;T⁻¹]) • x = (ξ : ℂ) • x :=
  T_smul _ ξ x

/-- On the skein module of `ℝ³` at `ξ` the variable `t` does not act as the multiplication by
a number other than `ξ`. -/
theorem T_smul_ne_euclidean (ξ ζ : ℂˣ) (h : ζ ≠ ξ) :
    (T 1 : ℂ[T;T⁻¹]) • mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) ≠
      (ζ : ℂ) • mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) := by
  intro h1
  rw [T_smul, ← sub_eq_zero, ← sub_smul, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact h (Units.ext (sub_eq_zero.1 h1).symm)
  · exact mkQ_empty_ne_zero_euclidean ξ h1

/-- In the skein module of `ℝ³` at `ξ` one positive twist of the framing multiplies the class of a
framed link by `-ξ³`. -/
theorem mkQ_framingTwist_euclidean (ξ : ℂˣ) {L L' : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L') =
      -((ξ : ℂ) ^ 3 • mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable L)) :=
  mkQ_framingTwist _ ξ h

/-- In the skein module of `ℝ³` at `ξ` the class of a trivial framed knot is `-ξ² - ξ⁻²` times
the class of the empty link. -/
theorem mkQ_trivialKnot_euclidean (ξ : ℂˣ) {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) K) :
    mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable K) =
      (-(ξ : ℂ) ^ 2 - ((ξ⁻¹ : ℂˣ) : ℂ) ^ 2) • mkQ (Manifold.Orientation.euclidean 3) ξ
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) := by
  rw [mkQ_mk_euclidean, IsTrivialKnot.bracket_eq ξ h]

/-- At `ξ = 1` the class of a trivial framed knot of `ℝ³` is `-2` times the class of the empty
link. -/
theorem mkQ_trivialKnot_one {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) K) :
    mkQ (Manifold.Orientation.euclidean 3) 1
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable K) =
      (-2 : ℂ) • mkQ (Manifold.Orientation.euclidean 3) 1
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) := by
  rw [mkQ_trivialKnot_euclidean 1 h]
  norm_num

/-- At the fourth root of unity `ξ = √-1` the class of a trivial framed knot of `ℝ³` is twice the
class of the empty link. -/
theorem mkQ_trivialKnot_I {K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : IsTrivialKnot (Manifold.Orientation.euclidean 3) K) :
    mkQ (Manifold.Orientation.euclidean 3) (Units.mk0 Complex.I Complex.I_ne_zero)
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable K) =
      (2 : ℂ) • mkQ (Manifold.Orientation.euclidean 3) (Units.mk0 Complex.I Complex.I_ne_zero)
        (SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) := by
  rw [mkQ_trivialKnot_euclidean _ h, Units.val_inv_eq_inv_val, Units.val_mk0, Complex.inv_I]
  congr 1
  rw [neg_sq, Complex.I_sq]
  norm_num

/-- The skein module of `ℝ³` over `ℂ[t, t⁻¹]` is not itself the skein module at `ξ`: the quotient
map is not injective, since `(t - ξ) [∅]` is not zero before the quotient is taken. -/
theorem not_injective_mkQ_euclidean (ξ : ℂˣ) :
    ¬ Function.Injective (mkQ (Manifold.Orientation.euclidean 3) ξ) := by
  intro hinj
  have h0 : mkQ (Manifold.Orientation.euclidean 3) ξ ((T 1 - C (ξ : ℂ)) •
      SkeinModule.mk (Manifold.Orientation.euclidean 3) ℂ[T;T⁻¹] laurentVariable ∅) = 0 :=
    (mkQ_eq_zero_iff _ ξ _).2 ⟨_, rfl⟩
  have h1 := hinj (h0.trans (map_zero _).symm)
  have h2 := congrArg (SkeinModule.bracketEquiv (laurentVariable : ℂ[T;T⁻¹]ˣ)) h1
  rw [map_smul, SkeinModule.bracketEquiv_mk, FramedLink.bracket_empty, map_zero, smul_eq_mul,
    mul_one] at h2
  have h3 := congrArg (eval₂ (RingHom.id ℂ) (-ξ)) h2
  rw [map_sub, eval₂_T, eval₂_C, zpow_one, map_zero, RingHom.id_apply, Units.val_neg] at h3
  have h4 : (ξ : ℂ) = 0 := by linear_combination (-1 / 2 : ℂ) * h3
  exact ξ.ne_zero h4

/-- **The skein module of the 3-sphere at `ξ` is a line.**  For every orientation of the 3-sphere
there is an isomorphism of complex vector spaces from `S_ξ(S³)` onto `ℂ` which sends the class
of the empty link to `1`. -/
theorem exists_linearEquiv_sphere
    (o : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) (ξ : ℂˣ) :
    ∃ e : SkeinModuleAt o ξ ≃ₗ[ℂ] ℂ,
      e (mkQ o ξ (SkeinModule.mk o ℂ[T;T⁻¹] laurentVariable ∅)) = 1 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_skeinModule o ξ
  obtain ⟨e', -, -, he', -⟩ := SkeinModule.exists_linearEquiv_sphere (R := ℂ) o ξ
  exact ⟨e.trans e', by rw [LinearEquiv.trans_apply, he, he']⟩

end Euclidean

end

end Skein.SkeinModuleAt
