import Canon.TensorCat.QuantumSixJ
import Canon.GroupCohomology.DijkgraafWittenSymbol
import Canon.Lemmas.TensorCat.SixJCoordinates
import Canon.Lemmas.TensorCat.FusionCoordinates
import Canon.Lemmas.TensorCat.RecouplingPentagon

/-!
# Tests for the quantum 6j-symbols

`TensorCat.quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C D` is the entry, at the basis vectors
`(n, A, B)` and `(m, C, D)`, of the matrix that relates the two bases of the morphisms from
`V_{i₄}` to the triple product of `V_{i₁}`, `V_{i₂}`, `V_{i₃}`.

* The transition equation: in a semisimple locally finite category over an algebraically closed
  field, the vector `(n, A, B)`, followed by the associativity isomorphism, is the combination
  of the vectors `(m, C, D)` with the symbols as coefficients, and the symbols are the only
  scalars with this property.
* The symbols are the matrix entries of the linear maps `TensorCat.sixJSymbol`.
* The choice of the simple objects is harmless: for any other objects of the classes, with
  the basis vectors carried along isomorphisms, the transition equation holds with the same
  symbols and determines them.
* The pentagon equation: the symbols solve the defining equation of 6j-symbols, which compares
  the two composites of transition matrices around the pentagon of the five bracketings of a
  fourfold tensor product.
* Rescaling the chosen basis vectors multiplies a symbol by the factors of `A` and `B` and the
  inverse factors of `C` and `D`.
* The triangle axiom: a symbol with the unit object in the second place, in bases that contain
  the vectors given by the unit constraints, is `1` or `0`; for multiples `μ` and `ν` of these
  vectors the non-zero symbols are `μ / ν`.
* In the semion category, which the literature identifies with the fusion category of the
  quantum group of `sl₂` at level `1`, the symbol with all four outer labels the semion is `-1`
  in bases normalised by the unit constraints; it is the Dijkgraaf–Witten symbol
  `DijkgraafWitten.sixJSymbol` of the cocycle of the category.
* Outside the setting of the source the symbols are zero as soon as the second family fails to
  be a basis.
-/

namespace TensorCat

namespace QuantumSixJSanity

universe w v u

open CategoryTheory MonoidalCategory TensorProduct DirectSum

section Formulas

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [DecidableEq (SimpleClass C)]
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))

/-- The quantum 6j-symbols are the matrix entries of the 6j-symbol `TensorCat.sixJSymbol`, a
linear map between tensor products of multiplicity spaces, in the chosen bases. -/
theorem sixJSymbol_tmul_eq_sum (i₁ i₂ i₃ i₄ n m : SimpleClass C) [Fintype (ι i₁ m i₄)]
    [Fintype (ι i₂ i₃ m)] (A : ι n i₃ i₄) (B : ι i₁ i₂ n) :
    sixJSymbol k C i₁ i₂ i₃ i₄ n m (β i₁ i₂ n B ⊗ₜ[k] β n i₃ i₄ A) =
      ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B p.1 p.2 •
        (β i₁ m i₄ p.1 ⊗ₜ[k] β i₂ i₃ m p.2) := by
  have h := ((β i₁ m i₄).tensorProduct (β i₂ i₃ m)).sum_repr
    (sixJSymbol k C i₁ i₂ i₃ i₄ n m (β i₁ i₂ n B ⊗ₜ[k] β n i₃ i₄ A))
  refine h.symm.trans (Finset.sum_congr rfl fun p _ => ?_)
  rw [Module.Basis.tensorProduct_apply]
  rfl

/-- A value is read off from an expansion: if the 6j-symbol sends `B ⊗ A` to the multiple
`c • (C ⊗ D)` of one basis vector, then the entry at `(C, D)` is `c`, and the entries at the
other pairs are `0`. -/
theorem quantumSixJ_of_sixJSymbol_eq_smul (i₁ i₂ i₃ i₄ n m : SimpleClass C)
    [DecidableEq (ι i₁ m i₄)] [DecidableEq (ι i₂ i₃ m)]
    (A : ι n i₃ i₄) (B : ι i₁ i₂ n) (C' : ι i₁ m i₄) (D : ι i₂ i₃ m) (c : k)
    (h : sixJSymbol k C i₁ i₂ i₃ i₄ n m (β i₁ i₂ n B ⊗ₜ[k] β n i₃ i₄ A) =
      c • (β i₁ m i₄ C' ⊗ₜ[k] β i₂ i₃ m D)) (C'' : ι i₁ m i₄) (D' : ι i₂ i₃ m) :
    quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C'' D' = if C'' = C' ∧ D' = D then c else 0 := by
  rw [quantumSixJ, h, map_smul, Finsupp.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply]
  by_cases h1 : C' = C'' <;> by_cases h2 : D = D' <;> simp [h1, h2, eq_comm]

/-- The default: where the composites through the simple objects `V_m` are not a basis of the
morphisms into `V_{i₁} ⊗ (V_{i₂} ⊗ V_{i₃})`, the symbols are zero. -/
theorem quantumSixJ_eq_zero_of_not_bijective (i₁ i₂ i₃ i₄ n m : SimpleClass C)
    (h : ¬ Function.Bijective (rightBracketing k C i₁ i₂ i₃ i₄))
    (A : ι n i₃ i₄) (B : ι i₁ i₂ n) (C' : ι i₁ m i₄) (D : ι i₂ i₃ m) :
    quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C' D = 0 := by
  rw [quantumSixJ, sixJSymbol_eq_zero_of_not_bijective k i₁ i₂ i₃ i₄ n m h, LinearMap.zero_apply,
    map_zero, Finsupp.zero_apply]

/-- Change of the bases: when every basis vector is multiplied by a unit, the symbol is
multiplied by the factors of `A` and `B` and by the inverses of the factors of `C` and `D`. -/
theorem quantumSixJ_unitsSMul (w : ∀ a b c : SimpleClass C, ι a b c → kˣ)
    (i₁ i₂ i₃ i₄ n m : SimpleClass C) (A : ι n i₃ i₄) (B : ι i₁ i₂ n) (C' : ι i₁ m i₄)
    (D : ι i₂ i₃ m) :
    quantumSixJ k C (fun a b c => (β a b c).unitsSMul (w a b c)) i₁ i₂ i₃ i₄ n m A B C' D =
      (w n i₃ i₄ A : k) * (w i₁ i₂ n B : k) * (((w i₁ m i₄ C')⁻¹ : kˣ) : k) *
        (((w i₂ i₃ m D)⁻¹ : kˣ) : k) * quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C' D := by
  rw [quantumSixJ, quantumSixJ, Module.Basis.tensorProduct_unitsSMul_repr,
    Module.Basis.unitsSMul_apply, Module.Basis.unitsSMul_apply, Units.smul_def, Units.smul_def,
    TensorProduct.smul_tmul_smul, map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul]
  ring

end Formulas

section Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [IsLocallyFinite k C] [IsSemisimple C] [DecidableEq (SimpleClass C)]
  {ι : SimpleClass C → SimpleClass C → SimpleClass C → Type*}
  (β : ∀ a b c : SimpleClass C, Module.Basis (ι a b c) k (fusionSpace k C a b c))

/-- The two bases are related by the matrix of the quantum 6j-symbols: the vector `(n, A, B)` of
the first basis, followed by the associativity isomorphism, is the combination of the vectors
`(m, C, D)` of the second basis whose coefficients are the symbols. -/
theorem comp_whiskerRight_comp_associator_hom_eq_sum [Fintype (SimpleClass C)]
    [∀ a b c, Fintype (ι a b c)] (i₁ i₂ i₃ i₄ n : SimpleClass C) (A : ι n i₃ i₄)
    (B : ι i₁ i₂ n) :
    (β n i₃ i₄ A : i₄.out ⟶ n.out ⊗ i₃.out) ≫ (β i₁ i₂ n B : n.out ⟶ i₁.out ⊗ i₂.out) ▷ i₃.out ≫
        (α_ i₁.out i₂.out i₃.out).hom =
      ∑ m, ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B p.1 p.2 •
        ((β i₁ m i₄ p.1 : i₄.out ⟶ i₁.out ⊗ m.out) ≫
          i₁.out ◁ (β i₂ i₃ m p.2 : m.out ⟶ i₂.out ⊗ i₃.out)) := by
  have h := comp_whiskerRight_comp_associator_hom_sum k i₁ i₂ i₃ i₄ n
    (fun l => rightBracketing k C i₁ i₂ i₃ i₄ ∘ₗ DirectSum.lof k (SimpleClass C)
      (fun l => fusionSpace k C i₁ l i₄ ⊗[k] fusionSpace k C i₂ i₃ l) l)
    (fun l a b => rightBracketing_lof_tmul k i₁ i₂ i₃ i₄ l a b)
    (β i₁ i₂ n B) (β n i₃ i₄ A)
  refine h.trans (Finset.sum_congr rfl fun m _ => ?_)
  rw [sixJSymbol_tmul_eq_sum k β, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_smul]
  exact congrArg (quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B p.1 p.2 • ·)
    (rightBracketing_lof_tmul k i₁ i₂ i₃ i₄ m _ _)

/-- The matrix is determined by this relation: a family of scalars `W` that expresses the vector
`(n, A, B)`, followed by the associativity isomorphism, in the vectors `(m, C, D)` is the family
of the quantum 6j-symbols. -/
theorem quantumSixJ_eq_of_comp_eq_sum [Fintype (SimpleClass C)]
    [∀ a b c, Fintype (ι a b c)] (i₁ i₂ i₃ i₄ n : SimpleClass C) (A : ι n i₃ i₄)
    (B : ι i₁ i₂ n) (W : ∀ m : SimpleClass C, ι i₁ m i₄ → ι i₂ i₃ m → k)
    (hW : (β n i₃ i₄ A : i₄.out ⟶ n.out ⊗ i₃.out) ≫
        (β i₁ i₂ n B : n.out ⟶ i₁.out ⊗ i₂.out) ▷ i₃.out ≫ (α_ i₁.out i₂.out i₃.out).hom =
      ∑ m, ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, W m p.1 p.2 •
        ((β i₁ m i₄ p.1 : i₄.out ⟶ i₁.out ⊗ m.out) ≫
          i₁.out ◁ (β i₂ i₃ m p.2 : m.out ⟶ i₂.out ⊗ i₃.out)))
    (m : SimpleClass C) (C' : ι i₁ m i₄) (D : ι i₂ i₃ m) :
    quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C' D = W m C' D := by
  classical
  have h1 : rightCombination k β i₁ i₂ i₃ i₄ (fun m => quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B) =
      rightCombination k β i₁ i₂ i₃ i₄ W := by
    apply (bijective_rightBracketing k i₁ i₂ i₃ i₄).1
    rw [rightBracketing_rightCombination, rightBracketing_rightCombination, ← hW,
      comp_whiskerRight_comp_associator_hom_eq_sum k β]
  have h2 := congrArg (fun x => ((β i₁ m i₄).tensorProduct (β i₂ i₃ m)).repr (x m) (C', D)) h1
  simp only [rightCombination_apply, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
    Finset.sum_apply, Pi.smul_apply, Module.Basis.tensorProduct_repr_tmul_apply,
    Module.Basis.repr_self, smul_eq_mul] at h2
  rw [Finset.sum_eq_single (C', D), Finset.sum_eq_single (C', D)] at h2
  · simpa using h2
  · rintro ⟨c, d⟩ _ hcd
    by_cases hc : c = C'
    · have hd : d ≠ D := fun hd => hcd (by rw [hc, hd])
      simp [Finsupp.single_apply, hd]
    · simp [Finsupp.single_apply, hc]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · rintro ⟨c, d⟩ _ hcd
    by_cases hc : c = C'
    · have hd : d ≠ D := fun hd => hcd (by rw [hc, hd])
      simp [Finsupp.single_apply, hd]
    · simp [Finsupp.single_apply, hc]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The choice of the simple objects `V_i` is harmless. Let `X_i` be any other objects of the
classes, with isomorphisms `e_i : V_i ≅ X_i`, and carry the basis vectors along them: a vector
`b` of `H^c_{a,b}` becomes `e_c⁻¹ ≫ b ≫ (e_a ⊗ e_b) : X_c ⟶ X_a ⊗ X_b`. Then the vectors so
obtained are related by the same matrix: the composite of the vectors of `A` and `B`, followed
by the associativity isomorphism of the objects `X_i`, is the combination of the composites of
the vectors of `C` and `D` whose coefficients are the symbols. -/
theorem comp_whiskerRight_comp_associator_hom_eq_sum_of_iso [Fintype (SimpleClass C)]
    [∀ a b c, Fintype (ι a b c)] (X : SimpleClass C → C) (e : ∀ i : SimpleClass C, i.out ≅ X i)
    (i₁ i₂ i₃ i₄ n : SimpleClass C) (A : ι n i₃ i₄) (B : ι i₁ i₂ n) :
    ((e i₄).inv ≫ (β n i₃ i₄ A : i₄.out ⟶ n.out ⊗ i₃.out) ≫ ((e n).hom ⊗ₘ (e i₃).hom)) ≫
        ((e n).inv ≫ (β i₁ i₂ n B : n.out ⟶ i₁.out ⊗ i₂.out) ≫
          ((e i₁).hom ⊗ₘ (e i₂).hom)) ▷ X i₃ ≫ (α_ (X i₁) (X i₂) (X i₃)).hom =
      ∑ m, ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B p.1 p.2 •
        (((e i₄).inv ≫ (β i₁ m i₄ p.1 : i₄.out ⟶ i₁.out ⊗ m.out) ≫
            ((e i₁).hom ⊗ₘ (e m).hom)) ≫
          X i₁ ◁ ((e m).inv ≫ (β i₂ i₃ m p.2 : m.out ⟶ i₂.out ⊗ i₃.out) ≫
            ((e i₂).hom ⊗ₘ (e i₃).hom))) := by
  refine (conj_comp_whiskerRight_comp_associator_hom (e i₁) (e i₂) (e i₃) (e i₄) (e n) _
    _).trans ((congrArg (fun z => (e i₄).inv ≫ z ≫
      ((e i₁).hom ⊗ₘ ((e i₂).hom ⊗ₘ (e i₃).hom)))
    (comp_whiskerRight_comp_associator_hom_eq_sum k β i₁ i₂ i₃ i₄ n A B)).trans ?_)
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul]
  exact congrArg _ (conj_comp_whiskerLeft (e i₁) (e i₂) (e i₃) (e i₄) (e m) _ _).symm

/-- The symbols are determined by this relation for any choice of the simple objects: if, for
objects `X_i` of the classes with isomorphisms `e_i : V_i ≅ X_i` and the basis vectors carried
along them, a family of scalars `W` expresses the composite of the vectors of `A` and `B`,
followed by the associativity isomorphism of the objects `X_i`, in the composites of the
vectors of `C` and `D`, then `W` is the family of the quantum 6j-symbols. -/
theorem quantumSixJ_eq_of_comp_eq_sum_of_iso [Fintype (SimpleClass C)]
    [∀ a b c, Fintype (ι a b c)] (X : SimpleClass C → C) (e : ∀ i : SimpleClass C, i.out ≅ X i)
    (i₁ i₂ i₃ i₄ n : SimpleClass C) (A : ι n i₃ i₄) (B : ι i₁ i₂ n)
    (W : ∀ m : SimpleClass C, ι i₁ m i₄ → ι i₂ i₃ m → k)
    (hW : ((e i₄).inv ≫ (β n i₃ i₄ A : i₄.out ⟶ n.out ⊗ i₃.out) ≫
          ((e n).hom ⊗ₘ (e i₃).hom)) ≫
        ((e n).inv ≫ (β i₁ i₂ n B : n.out ⟶ i₁.out ⊗ i₂.out) ≫
          ((e i₁).hom ⊗ₘ (e i₂).hom)) ▷ X i₃ ≫ (α_ (X i₁) (X i₂) (X i₃)).hom =
      ∑ m, ∑ p : ι i₁ m i₄ × ι i₂ i₃ m, W m p.1 p.2 •
        (((e i₄).inv ≫ (β i₁ m i₄ p.1 : i₄.out ⟶ i₁.out ⊗ m.out) ≫
            ((e i₁).hom ⊗ₘ (e m).hom)) ≫
          X i₁ ◁ ((e m).inv ≫ (β i₂ i₃ m p.2 : m.out ⟶ i₂.out ⊗ i₃.out) ≫
            ((e i₂).hom ⊗ₘ (e i₃).hom))))
    (m : SimpleClass C) (C' : ι i₁ m i₄) (D : ι i₂ i₃ m) :
    quantumSixJ k C β i₁ i₂ i₃ i₄ n m A B C' D = W m C' D := by
  have hinj : ∀ z z' : i₄.out ⟶ i₁.out ⊗ (i₂.out ⊗ i₃.out),
      (e i₄).inv ≫ z ≫ ((e i₁).hom ⊗ₘ ((e i₂).hom ⊗ₘ (e i₃).hom)) =
        (e i₄).inv ≫ z' ≫ ((e i₁).hom ⊗ₘ ((e i₂).hom ⊗ₘ (e i₃).hom)) → z = z' :=
    fun z z' h => (cancel_mono ((e i₁).hom ⊗ₘ ((e i₂).hom ⊗ₘ (e i₃).hom))).1
      ((cancel_epi (e i₄).inv).1 h)
  refine quantumSixJ_eq_of_comp_eq_sum k β i₁ i₂ i₃ i₄ n A B W (hinj _ _ ?_) m C' D
  refine (conj_comp_whiskerRight_comp_associator_hom (e i₁) (e i₂) (e i₃) (e i₄) (e n) _
    _).symm.trans (hW.trans ?_)
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Preadditive.sum_comp, Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Linear.smul_comp, Linear.comp_smul]
  exact congrArg _ (conj_comp_whiskerLeft (e i₁) (e i₂) (e i₃) (e i₄) (e m) _ _)

/-- The pentagon equation. The morphisms from `V_p` to `((V_a ⊗ V_b) ⊗ V_c) ⊗ V_d` have the
basis of the composites `V_p ⟶ V_e ⊗ V_d ⟶ (V_f ⊗ V_c) ⊗ V_d ⟶ ((V_a ⊗ V_b) ⊗ V_c) ⊗ V_d` of
basis vectors `X`, `Y`, `Z`, and the morphisms from `V_p` to `V_a ⊗ (V_b ⊗ (V_c ⊗ V_d))` have
the basis of the composites `V_p ⟶ V_a ⊗ V_h ⟶ V_a ⊗ (V_b ⊗ V_g) ⟶ V_a ⊗ (V_b ⊗ (V_c ⊗ V_d))`
of basis vectors `C`, `D'`, `D`. The two chains of associativity isomorphisms between the two
bracketings agree by the pentagon axiom, so the two products of matrices of symbols along them
have the same entries: a sum of products of two symbols, over the basis vectors `F` of
`H^p_{f,g}`, equals a sum of products of three symbols, over the labels `q` and the basis
vectors `U` of `H^e_{a,q}`, `T` of `H^q_{b,c}` and `R` of `H^h_{q,d}`. This is the equation
`pentagon` of `FusionRule.IsSixjSymbols`, for bases indexed by arbitrary finite types. -/
theorem quantumSixJ_pentagon [Fintype (SimpleClass C)] [∀ a b c, Fintype (ι a b c)]
    (a b c d p e f g h : SimpleClass C) (X : ι e d p) (Y : ι f c e) (Z : ι a b f)
    (C' : ι a h p) (D' : ι b g h) (D : ι c d g) :
    ∑ F : ι f g p, quantumSixJ k C β f c d p e g X Y F D *
        quantumSixJ k C β a b g p f h F Z C' D' =
      ∑ q, ∑ U : ι a q e, ∑ T : ι b c q, ∑ R : ι q d h,
        quantumSixJ k C β a b c e f q Y Z U T * quantumSixJ k C β a q d p e h X U C' R *
          quantumSixJ k C β b c d h q g R T D' D :=
  pentagon_of_recoupling (fun i : SimpleClass C => i.out)
    (fun a b c (i : ι a b c) => (β a b c i : c.out ⟶ a.out ⊗ b.out)) (quantumSixJ k C β)
    (comp_whiskerRight_comp_associator_hom_eq_sum k β) (exists_coord_comp_whiskerLeft k β)
    (exists_coord_comp_whiskerLeft_basis k β) a b c d p e f g h X Y Z C' D' D

/-- The triangle axiom. Let the simple object of the class `o` be isomorphic to the unit object,
and let the basis vectors `R` of `H^{i₁}_{i₁,o}` and `U` of `H^{i₃}_{o,i₃}` be the multiples
`μ` and `ν` of the vectors `ρ⁻¹ ≫ (V_{i₁} ◁ e)` and `λ⁻¹ ≫ (e ▷ V_{i₃})` given by the unit
constraints. Then the symbol with `i₂ = o`, `n = i₁`, `m = i₃` and `B = R` is `μ / ν` for
`C = A` and `D = U`, and `0` for the other pairs `(C, D)`. -/
theorem mul_quantumSixJ_unit_middle (o i₁ i₃ i₄ : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    [DecidableEq (ι i₁ i₃ i₄)] [DecidableEq (ι o i₃ i₃)] (A : ι i₁ i₃ i₄) (R : ι i₁ o i₁)
    (U : ι o i₃ i₃) (μ ν : k)
    (hR : (β i₁ o i₁ R : i₁.out ⟶ i₁.out ⊗ o.out) = μ • ((ρ_ i₁.out).inv ≫ i₁.out ◁ e.hom))
    (hU : (β o i₃ i₃ U : i₃.out ⟶ o.out ⊗ i₃.out) = ν • ((λ_ i₃.out).inv ≫ e.hom ▷ i₃.out))
    (C' : ι i₁ i₃ i₄) (D : ι o i₃ i₃) :
    ν * quantumSixJ k C β i₁ o i₃ i₄ i₁ i₃ A R C' D = if C' = A ∧ D = U then μ else 0 :=
  mul_repr_sixJSymbol_unit_middle k β o i₁ i₃ i₄ e A R U μ ν hR hU C' D

/-- Normalisation: in bases that contain the vectors `R = ρ⁻¹ ≫ (V_{i₁} ◁ e)` and
`U = λ⁻¹ ≫ (e ▷ V_{i₃})` given by the unit constraints, the symbol with `i₂ = o`, `n = i₁`,
`m = i₃` and `B = R` is `1` for `C = A` and `D = U`, and `0` for the other pairs `(C, D)`. -/
theorem quantumSixJ_unit_middle (o i₁ i₃ i₄ : SimpleClass C) (e : 𝟙_ C ≅ o.out)
    [DecidableEq (ι i₁ i₃ i₄)] [DecidableEq (ι o i₃ i₃)] (A : ι i₁ i₃ i₄) (R : ι i₁ o i₁)
    (U : ι o i₃ i₃)
    (hR : (β i₁ o i₁ R : i₁.out ⟶ i₁.out ⊗ o.out) = (ρ_ i₁.out).inv ≫ i₁.out ◁ e.hom)
    (hU : (β o i₃ i₃ U : i₃.out ⟶ o.out ⊗ i₃.out) = (λ_ i₃.out).inv ≫ e.hom ▷ i₃.out)
    (C' : ι i₁ i₃ i₄) (D : ι o i₃ i₃) :
    quantumSixJ k C β i₁ o i₃ i₄ i₁ i₃ A R C' D = if C' = A ∧ D = U then 1 else 0 := by
  have h := mul_quantumSixJ_unit_middle k β o i₁ i₃ i₄ e A R U 1 1
    (hR.trans (one_smul k _).symm) (hU.trans (one_smul k _).symm) C' D
  rwa [one_mul] at h

end Semisimple

/-! ### The semion -/

section Semion

open VecG groupCohomology

variable [DecidableEq SemionClass] {ι : SemionClass → SemionClass → SemionClass → Type*}
  (β : ∀ a b c : SemionClass, Module.Basis (ι a b c) ℂ
    (fusionSpace ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) a b c))
  {s o : SemionClass}

/-- A value. In the semion category, graded vector spaces of the group with two elements whose
associator is `-1` on the triple of generators, let `s` be the class of the semion and `o` the
class of the unit object. If the basis vectors `A` of `H^s_{o,s}` and `C` of `H^s_{s,o}` are
the multiples `μ` and `ν` of the vectors given by the left and right unit constraints, then the
symbol with outer labels `s`, `s`, `s`, `s`, inner labels `o`, `o` and `D = B` is `-μ / ν`. -/
theorem mul_quantumSixJ_semion (hs : s = semionClass genTwo) (ho : o = semionClass 1)
    (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ o.out)
    (A : ι o s s) (B : ι s s o) (C' : ι s o s) (μ ν : ℂ)
    (hA : (β o s s A : s.out ⟶ o.out ⊗ s.out) = μ • ((λ_ s.out).inv ≫ e.hom ▷ s.out))
    (hC : (β s o s C' : s.out ⟶ s.out ⊗ o.out) = ν • ((ρ_ s.out).inv ≫ s.out ◁ e.hom)) :
    ν * quantumSixJ ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) β s s s s o o A B C' B =
      -μ := by
  subst hs ho
  exact mul_repr_sixJSymbol_semion β e A B C' μ ν hA hC

/-- The quantum 6j-symbol of the semion is `-1`, its Frobenius–Schur indicator, in bases that
contain the vectors given by the unit constraints. With the trivial associator it would be
`1`. -/
theorem quantumSixJ_semion (hs : s = semionClass genTwo) (ho : o = semionClass 1)
    (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ o.out)
    (A : ι o s s) (B : ι s s o) (C' : ι s o s)
    (hA : (β o s s A : s.out ⟶ o.out ⊗ s.out) = (λ_ s.out).inv ≫ e.hom ▷ s.out)
    (hC : (β s o s C' : s.out ⟶ s.out ⊗ o.out) = (ρ_ s.out).inv ≫ s.out ◁ e.hom) :
    quantumSixJ ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) β s s s s o o A B C' B =
      -1 := by
  have h := mul_quantumSixJ_semion β hs ho e A B C' 1 1 (hA.trans (one_smul ℂ _).symm)
    (hC.trans (one_smul ℂ _).symm)
  rwa [one_mul] at h

/-- The same value as a Dijkgraaf–Witten symbol. In bases that contain the vectors given by the
unit constraints, the symbol of the semion category with the semion in the four outer places and
the unit in the two inner ones is the symbol `DijkgraafWitten.sixJSymbol` of the cocycle of the
category on the flat tetrahedron whose edges `01`, `12`, `23` and `03` carry the generator and
whose edges `02` and `13` carry the unit. -/
theorem quantumSixJ_semion_eq_sixJSymbol (hs : s = semionClass genTwo)
    (ho : o = semionClass 1)
    (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ o.out)
    (A : ι o s s) (B : ι s s o) (C' : ι s o s)
    (hA : (β o s s A : s.out ⟶ o.out ⊗ s.out) = (λ_ s.out).inv ≫ e.hom ▷ s.out)
    (hC : (β s o s C' : s.out ⟶ s.out ⊗ o.out) = (ρ_ s.out).inv ≫ s.out ◁ e.hom) :
    quantumSixJ ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) β s s s s o o A B C' B =
      DijkgraafWitten.sixJSymbol (mulAbelianCocycles₃.toCocycle semion)
        genTwo genTwo genTwo 1 1 genTwo := by
  rw [quantumSixJ_semion β hs ho e A B C' hA hC, DijkgraafWitten.sixJSymbol,
    if_pos ⟨by decide, by decide, by decide⟩]
  change (-1 : ℂ) = (((if genTwo = genTwo ∧ genTwo = genTwo ∧ genTwo = genTwo then -1 else 1 :
    ℂˣ) : ℂˣ) : ℂ)
  rw [if_pos ⟨rfl, rfl, rfl⟩, Units.val_neg, Units.val_one]

omit [DecidableEq SemionClass] in
/-- The test `TensorCat.QuantumSixJSanity.mul_quantumSixJ_semion` is not empty, whatever the
bases: the unit object is the chosen simple object of its class up to isomorphism, the three
fusion spaces have basis vectors, and every basis vector of `H^s_{o,s}` and of `H^s_{s,o}` is a
multiple of the vector given by the unit constraint. -/
theorem exists_semion_normalisation (hs : s = semionClass genTwo) (ho : o = semionClass 1) :
    Nonempty (𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ o.out) ∧
      Nonempty (ι o s s) ∧ Nonempty (ι s s o) ∧ Nonempty (ι s o s) ∧
      ∀ (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ o.out) (A : ι o s s)
        (C' : ι s o s),
        ∃ μ ν : ℂ,
          (β o s s A : s.out ⟶ o.out ⊗ s.out) = μ • ((λ_ s.out).inv ≫ e.hom ▷ s.out) ∧
          (β s o s C' : s.out ⟶ s.out ⊗ o.out) = ν • ((ρ_ s.out).inv ≫ s.out ◁ e.hom) := by
  subst hs ho
  exact exists_semion_coordinates β

omit [DecidableEq SemionClass] in
/-- The test `TensorCat.QuantumSixJSanity.mul_quantumSixJ_unit_middle` is not empty: in the
semion category, with the semion `s` in the first place and the unit object in the third, there
are basis vectors `R` of `H^s_{s,o}` and `U` of `H^o_{o,o}`, whatever the bases, and they are
multiples of the vectors given by the unit constraints. -/
theorem exists_semion_unit_normalisation (hs : s = semionClass genTwo)
    (ho : o = semionClass 1) :
    ∃ (e : 𝟙_ (VecG ℂ (mulAbelianCocycles₃.toCocycle semion)) ≅ o.out) (R : ι s o s)
      (U : ι o o o) (μ ν : ℂ),
      (β s o s R : s.out ⟶ s.out ⊗ o.out) = μ • ((ρ_ s.out).inv ≫ s.out ◁ e.hom) ∧
      (β o o o U : o.out ⟶ o.out ⊗ o.out) = ν • ((λ_ o.out).inv ≫ e.hom ▷ o.out) := by
  subst hs ho
  exact exists_semion_unit_coordinates β

end Semion

end QuantumSixJSanity

end TensorCat
