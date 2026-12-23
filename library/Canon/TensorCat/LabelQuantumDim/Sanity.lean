/-
Tests for the quantum dimensions of the labels of a modular category.
-/
import Canon.TensorCat.LabelQuantumDim
import Canon.TensorCat.QuantumDimension
import Canon.TensorCat.Modular.Sanity
import Canon.CategoryTheory.Monoidal.Ribbon.Balanced
import Canon.Lemmas.QuantumSl2.IsingDimensions
import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Tests for the quantum dimensions of a modular category

* The circle: in a modular category the quantum dimension of a label times the identity of the
  unit object is the closed loop coloured by its representative, written with the braiding and
  the twist, and it is the trace of the identity of every simple object of the class; the unit
  label has the quantum dimension `1`.  When the category is not modular the value is `0`.
* Rules: a label and its dual have the same quantum dimension; over an algebraically closed
  field no quantum dimension is `0`; the squares add up to the dimension of the category; the
  column of the unit label of the S-matrix consists of the quantum dimensions; the quantum
  dimensions are a character of the fusion rules; a kink multiplies the value of the circle by
  the twist.
* Links: in a modular category the quantum dimension of a label is the quantum dimension
  `TensorCat.quantumDimension` of its representative, and, for a ribbon category given by the
  class `CategoryTheory.RibbonCategory`, it is `CategoryTheory.RibbonCategory.qdim`.
* Values: `1` for vector spaces; `1` for every label of a modular category of graded vector
  spaces, such as the semion category, where the twist of the non-trivial label is `i`; the
  quantum integers `[n + 1]_q` for quantum `sl₂` at a root of unity, and `1`, `d`, `1` with
  `d ^ 2 = 2` in the case with three labels, `d = √2` over the complex numbers.
* Categories that are not modular, where the value is `0`: quantum `sl₂` when `q ^ ℓ = 1`, the
  representations of the group with two elements, graded vector spaces with the trivial
  braiding, super vector spaces.
-/

namespace TensorCat

namespace LabelQuantumDimSanity

universe w v u

open CategoryTheory MonoidalCategory Module

/-! ### The circle -/

section Circle

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- When `θ` does not make the category modular the quantum dimension of every label is the
default `0`. -/
theorem quantumDim_eq_zero_of_not_isModular (h : ¬ IsModular k θ) (a : SimpleClass C) :
    a.quantumDim k θ = 0 :=
  if_neg h

/-- The value of the circle: in a modular category the quantum dimension of a label `a` times
the identity of the unit object is the closed loop coloured by the representative `X` of `a`,
made of the coevaluation of `X`, the twist of `X`, the braiding of `X` with its dual and the
evaluation of `X`.  The twist undoes the kink that the braiding makes, so that the loop is the
circle with framing zero. -/
theorem quantumDim_smul_id_unit (h : IsModular k θ) (a : SimpleClass C) :
    a.quantumDim k θ • 𝟙 (𝟙_ C) =
      η_ a.out (a.outᘁ : C) ≫ θ.hom.app a.out ▷ (a.outᘁ : C) ≫ (β_ a.out (a.outᘁ : C)).hom ≫
        ε_ a.out (a.outᘁ : C) := by
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := h.1.1.unit_end
  have h1 := ModularSanity.ribbonScalarDim_smul_id_unit k θ hU a.out
  rw [ribbonDim, ribbonTrace_eq_braiding_comp_evaluation, Category.id_comp] at h1
  exact (congrArg (· • 𝟙 (𝟙_ C)) (if_pos h)).trans h1

/-- The same value as a quantum trace: in a modular category the quantum dimension of a label
times the identity of the unit object is the trace `TensorCat.ribbonTrace` of the identity of
its representative. -/
theorem quantumDim_smul_id_unit_eq_ribbonTrace (h : IsModular k θ) (a : SimpleClass C) :
    a.quantumDim k θ • 𝟙 (𝟙_ C) = ribbonTrace θ (𝟙 a.out) := by
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := h.1.1.unit_end
  exact (congrArg (· • 𝟙 (𝟙_ C)) (if_pos h)).trans
    (ModularSanity.ribbonScalarDim_smul_id_unit k θ hU a.out)

/-- The choice of the representative does not matter: in a modular category the quantum
dimension of the label of a simple object `X` times the identity of the unit object is the
trace of the identity of `X` itself. -/
theorem quantumDim_mk_smul_id_unit (h : IsModular k θ) (X : C) [Simple X] :
    (SimpleClass.mk X).quantumDim k θ • 𝟙 (𝟙_ C) = ribbonTrace θ (𝟙 X) := by
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  rw [quantumDim_smul_id_unit_eq_ribbonTrace k θ h]
  exact ribbonDim_eq_of_iso θ e

/-- The unit label has the quantum dimension `1`, the value of the empty link. -/
theorem quantumDim_unit [IsFusion k C] (h : IsModular k θ) :
    (SimpleClass.unit k C).quantumDim k θ = 1 := by
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have h1 : 𝟙 (𝟙_ C) ≠ 0 :=
    id_ne_zero_of_injective_algebraMap (k := k) h.1.1.unit_end.1
  exact (if_pos h).trans ((ribbonScalarDim_eq_of_iso k θ e).trans
    (h.1.2.1.ribbonScalarDim_unit k h1))

end Circle

/-! ### Rules -/

section Rules

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- A label and its dual label have the same quantum dimension. -/
theorem quantumDim_dual [IsFusion k C] (h : IsModular k θ) (a : SimpleClass C) :
    (SimpleClass.dual k a).quantumDim k θ = a.quantumDim k θ :=
  (if_pos h).trans ((ModularSanity.ribbonScalarDim_dual k θ h.1 a).trans (if_pos h).symm)

/-- Over an algebraically closed field no label of a modular category has quantum dimension
`0`. -/
theorem quantumDim_ne_zero [IsAlgClosed k] (h : IsModular k θ) (a : SimpleClass C) :
    a.quantumDim k θ ≠ 0 := by
  have := h.1.1
  exact (if_pos h).trans_ne (ribbonScalarDim_ne_zero k θ a.out)

/-- The squares of the quantum dimensions of the labels of a modular category add up to the
dimension `TensorCat.premodularDim` of the category, the number `D ^ 2` of the source. -/
theorem sum_quantumDim_sq [Fintype (SimpleClass C)] (h : IsModular k θ) :
    ∑ a : SimpleClass C, a.quantumDim k θ ^ 2 = premodularDim k θ := by
  rw [ModularSanity.premodularDim_eq_sum k θ h.1]
  exact Finset.sum_congr rfl fun a _ => congrArg (· ^ 2) (if_pos h)

/-- The Hopf link with one component coloured by the unit label is the circle coloured by the
other label: the column of the unit label of the S-matrix of a modular category consists of
the quantum dimensions. -/
theorem sMatrix_unit_right [IsFusion k C] (h : IsModular k θ) (a : SimpleClass C) :
    sMatrix k θ a (SimpleClass.unit k C) = a.quantumDim k θ :=
  (ModularSanity.sMatrix_unit_right_eq k θ a).trans (if_pos h).symm

/-- The quantum dimensions form a character of the fusion rules: over an algebraically closed
field, `d_a d_b = ∑_c N_{ab}^c d_c` for the labels of a modular category. -/
theorem quantumDim_mul_quantumDim [IsAlgClosed k] [IsFusion k C] [Fintype (SimpleClass C)]
    (h : IsModular k θ) (a b : SimpleClass C) :
    a.quantumDim k θ * b.quantumDim k θ =
      ∑ c : SimpleClass C, (fusionCoeff k a.out b.out c.out : k) * c.quantumDim k θ := by
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := h.1.1.unit_end
  have h1 := ModularSanity.ribbonScalarDim_tensor k θ hU h.1.2.1 a.out b.out
  rw [ribbonScalarDim_eq_sum k θ (a.out ⊗ b.out)] at h1
  simp only [SimpleClass.quantumDim, if_pos h]
  exact h1.symm

/-- A kink multiplies the value by the twist: over an algebraically closed field, the trace of
the twist of the representative of a label `a` of a modular category, the value of the circle
with framing one, is `θ_a d_a`. -/
theorem endScalar_ribbonTrace_twist [IsAlgClosed k] [IsFusion k C] (h : IsModular k θ)
    (a : SimpleClass C) :
    endScalar k (ribbonTrace θ (θ.hom.app a.out)) = twistScalar k θ a.out * a.quantumDim k θ :=
  (ModularSanity.endScalar_ribbonTrace_twist k θ a).trans
    (congrArg (twistScalar k θ a.out * ·) (if_pos h).symm)

/-- In a modular category the quantum dimension of a label is the quantum dimension
`TensorCat.quantumDimension` of its representative, the value of the loop coloured by an
object of a ribbon category. -/
theorem quantumDim_eq_quantumDimension (h : IsModular k θ) (a : SimpleClass C) :
    a.quantumDim k θ = quantumDimension k θ a.out :=
  (if_pos h).trans (if_pos h.1.2).symm

end Rules

/-! ### Values in modular categories -/

section Values

open groupCohomology

/-- Vector spaces with the trivial twist: the only label has the quantum dimension `1`. -/
theorem quantumDim_vec (k : Type u) [Field k] (a : SimpleClass (FGModuleCat.{u} k)) :
    a.quantumDim k (Iso.refl (𝟭 (FGModuleCat.{u} k))) = 1 := by
  refine (if_pos (ModularSanity.isModular_vec k)).trans ?_
  rw [ModularSanity.ribbonScalarDim_vec, fgModuleCat_finrank_simpleClass_out, Nat.cast_one]

/-- A modular category of graded vector spaces of an abelian group, with the braiding of an
abelian 3-cocycle and its twist: every label has the quantum dimension `1`. -/
theorem quantumDim_vecG {k : Type u} [Field k] {G : Type v} [CommGroup G]
    (ζ : mulAbelianCocycles₃ G kˣ) (h : IsModular k (VecG.twist ζ)) (g : G) :
    (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle ζ) g).quantumDim k (VecG.twist ζ) =
      1 :=
  (if_pos h).trans (VecG.endScalar_ribbonDim_twist_out ζ g)

/-- The semion category: both labels have the quantum dimension `1`, although the twist of the
representative of the non-trivial label is `i`.  The quantum dimension is not the twist. -/
theorem quantumDim_semion
    (a : SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle))) :
    a.quantumDim ℂ (VecG.twist ModularSanity.semionCocycle) = 1 ∧
      twistScalar ℂ (VecG.twist ModularSanity.semionCocycle)
        (VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle)
          (Multiplicative.ofAdd 1)).out = Complex.I := by
  constructor
  · obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ
      (mulAbelianCocycles₃.toCocycle ModularSanity.semionCocycle)).surjective a
    exact quantumDim_vecG _ ModularSanity.isModular_semion g
  · rw [twistScalar, VecG.endScalar_twist_out]
    change ((Units.mk0 Complex.I Complex.I_ne_zero ^ (1 * 1) : ℂˣ) : ℂ) = _
    rw [mul_one, pow_one, Units.val_mk0]

end Values

/-! ### Quantum `sl₂` at a root of unity -/

section QuantumSlTwo

open QuantumSl2 QuantumSl2.FundamentalQuotient QuantumGroup

variable {k : Type u} [Field k] {s : kˣ} {ℓ : ℕ}

/-- Quantum `sl₂` at a root of unity: when `q ^ 2 = s ^ 4` is a primitive root of unity of
order `ℓ ≥ 2` and `q ^ ℓ ≠ 1`, the quotient category with its twist is modular; the
representative of every label is one of the simple objects `W_0, …, W_{ℓ-2}`, and the quantum
dimension of the label of `W_n` is the quantum integer `[n + 1]_q`. -/
theorem quantumDim_fundamentalQuotient (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)
    (hq : (s : k) ^ (2 * ℓ) ≠ 1) (a : SimpleClass (FundamentalQuotient s)) :
    ∃ n, n + 1 < ℓ ∧ Nonempty (a.out ≅ weylSeq hℓ hs n) ∧
      a.quantumDim k (twist s) = qInt (s ^ 2) ((n : ℤ) + 1) := by
  obtain ⟨n, hn, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs a.out inferInstance
  refine ⟨n, hn, ⟨e⟩, ?_⟩
  have h := isFundamentalSummand_weylModule_of_lt hℓ hs (show n < ℓ by omega)
  rw [SimpleClass.quantumDim, if_pos (isModular_twist hℓ hs hq),
    ribbonScalarDim_eq_of_iso k (twist s) e, weylSeq_eq hℓ hs (by omega) h,
    ribbonScalarDim_twist_weyl hℓ hs h]

/-- The case `ℓ = 4`, with the fusion rules of the Ising category: there are three labels, with
the quantum dimensions `1`, `d`, `1`, where `d = s ^ 2 + s ^ (-2)` has the square `2`.  A
quantum dimension need not be an integer. -/
theorem exists_equiv_quantumDim_of_four [IsAlgClosed k] (hs : IsPrimitiveRoot ((s : k) ^ 4) 4) :
    ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      (∀ i, (e i).quantumDim k (twist s) = ![1, (s : k) ^ 2 + ((s : k) ^ 2)⁻¹, 1] i) ∧
        ((s : k) ^ 2 + ((s : k) ^ 2)⁻¹) ^ 2 = 2 := by
  obtain ⟨e, -, -, hd, -⟩ := exists_simpleClass_equiv_ribbonScalarDim_of_four hs
  have hq : (s : k) ^ (2 * 4) ≠ 1 := by
    rw [show 2 * 4 = 4 * 2 from rfl, pow_mul]
    exact hs.pow_ne_one_of_pos_of_lt (by norm_num) (by norm_num)
  exact ⟨e, fun i => (if_pos (isModular_twist (by norm_num) hs hq)).trans (hd i),
    sq_add_inv_sq_of_four hs⟩

/-- Over the complex numbers with `s = exp(2πi/16)`: the three labels have the quantum
dimensions `1`, `√2`, `1`, the quantum dimensions of the Ising category. -/
theorem exists_equiv_quantumDim_exp_sixteenth {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 16)) :
    ∃ e : Fin 3 ≃ SimpleClass (FundamentalQuotient s),
      ∀ i, (e i).quantumDim ℂ (twist s) = ![1, ((Real.sqrt 2 : ℝ) : ℂ), 1] i := by
  obtain ⟨e, hd, -⟩ :=
    exists_equiv_quantumDim_of_four (isPrimitiveRoot_pow_four_of_eq_exp_sixteenth hs)
  refine ⟨e, fun i => ?_⟩
  rw [hd i, sq_add_inv_sq_of_eq_exp_sixteenth hs]

/-- When `q ^ ℓ = 1` and `ℓ ≥ 3` the quotient category of quantum `sl₂` is pre-modular and not
modular: every label gets the default `0`, although the loop coloured by the unit object has
the value `1`. -/
theorem quantumDim_fundamentalQuotient_of_pow_eq_one (h3 : 3 ≤ ℓ)
    (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ) (hq : (s : k) ^ (2 * ℓ) = 1)
    (a : SimpleClass (FundamentalQuotient s)) :
    a.quantumDim k (twist s) = 0 ∧
      ribbonScalarDim k (twist s) (𝟙_ (FundamentalQuotient s)) = 1 := by
  have hℓ : 2 ≤ ℓ := by omega
  refine ⟨if_neg (not_isModular_twist hℓ hs h3 hq), ?_⟩
  exact (isRibbon_twist hℓ hs).1.ribbonScalarDim_unit k
    (id_ne_zero_of_injective_algebraMap (k := k) (bijective_algebraMap_end_unit hℓ hs).1)

end QuantumSlTwo

/-! ### Categories that are not modular -/

section NotModular

open groupCohomology

/-- The rational representations of the group with two elements, with the trivial twist, form
a pre-modular category that is not modular: every label gets the default `0`. -/
theorem quantumDim_rep (a : SimpleClass (FDRep ℚ ℤˣ)) :
    a.quantumDim ℚ (Iso.refl (𝟭 (FDRep ℚ ℤˣ))) = 0 :=
  if_neg ModularSanity.not_isModular_rep

/-- Graded vector spaces of a finite abelian group with more than one element, with the trivial
associator and braiding, are not modular: every label gets the default `0`, although the loop
coloured by its representative has the value `1`. -/
theorem quantumDim_vecG_one {k : Type u} [Field k] {G : Type v} [CommGroup G] [Finite G]
    [Nontrivial G] (g : G) :
    (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))
        g).quantumDim k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ)) = 0 ∧
      ribbonScalarDim k (VecG.twist (1 : mulAbelianCocycles₃ G kˣ))
        (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle (1 : mulAbelianCocycles₃ G kˣ))
          g).out = 1 :=
  ⟨if_neg ModularSanity.not_isModular_vecG_one, VecG.endScalar_ribbonDim_twist_out _ g⟩

/-- Super vector spaces are pre-modular and not modular: both labels get the default `0`. -/
theorem quantumDim_superVec (k : Type u) [Field k] (g : Multiplicative (ZMod 2)) :
    (VecG.simpleClassEquiv k (mulAbelianCocycles₃.toCocycle (ModularSanity.superCocycle k))
      g).quantumDim k (VecG.twist (ModularSanity.superCocycle k)) = 0 :=
  if_neg ModularSanity.not_isModular_superVec

end NotModular

/-! ### Ribbon categories as a class -/

section RibbonClass

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [RibbonCategory C]
  [IsAbsolutelySimple k (𝟙_ C)]

/-- For a ribbon category given by the class `CategoryTheory.RibbonCategory`, whose twist is
`θ`, and which `θ` makes modular, the quantum dimension of a label is the quantum dimension
`CategoryTheory.RibbonCategory.qdim` of its representative. -/
theorem quantumDim_eq_qdim (θ : 𝟭 C ≅ 𝟭 C)
    (hθ : ∀ X : C, θ.hom.app X = (BalancedCategory.twist X).hom) (h : IsModular k θ)
    (a : SimpleClass C) : a.quantumDim k θ = RibbonCategory.qdim k a.out := by
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := h.1.1.unit_end
  have h1 : 𝟙 (𝟙_ C) ≠ 0 := id_ne_zero_of_injective_algebraMap (k := k) hU.1
  have hd : RibbonCategory.dim a.out = ribbonDim θ a.out := by
    simp only [RibbonCategory.dim, RibbonCategory.canonicalPivotal, ribbonDim, ribbonTrace,
      quantumTraceB, drinfeldMorphism, Category.id_comp, hθ]
  have hs : algebraMap k (End (𝟙_ C)) (RibbonCategory.qdim k a.out) = RibbonCategory.dim a.out :=
    Classical.choose_spec
      (IsAbsolutelySimple.surjective_algebraMap (k := k) (X := 𝟙_ C) (RibbonCategory.dim a.out))
  rw [SimpleClass.quantumDim, if_pos h, ribbonScalarDim, ← hd, ← hs, algebraMap_end_apply]
  exact endScalar_smul_id k h1 _

end RibbonClass

end LabelQuantumDimSanity

end TensorCat
