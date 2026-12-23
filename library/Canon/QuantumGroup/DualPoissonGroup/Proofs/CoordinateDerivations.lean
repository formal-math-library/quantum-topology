/-
The translations of the l-centre in the coordinates of the dual group.
-/
import Canon.QuantumGroup.DualPoissonGroup.Proofs.Translations
import Canon.QuantumGroup.DualPoissonGroup.Proofs.CoordinateChange
import Canon.Lemmas.RingTheory.DerivationPairingNormalizer

/-!
# The translations in the coordinates of the two unipotent groups

Let `Δ` be a comultiplication of `Z₀` that is triangular in the coordinates.  The translations by
the tangent vectors of `𝔫₊` preserve the polynomials in the `y_r z ^ β_r` and give there a Lie
algebra of derivations as in `DerivationPairing`; so do those of `𝔫₋` on the polynomials in the
`x_r`.

## Main definitions

* `Uq.translationMap`: the translation by a tangent vector.
* `Uq.rootHeight`: the height of the root of a coordinate.

## Main results

* `Uq.exists_posDerivations`, `Uq.exists_negDerivations`: the two Lie algebras of derivations.
-/

noncomputable section

open AddMonoidAlgebra LaurentCotangent InfinitesimalTranslation MvPolynomial
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace QuantumGroup

namespace Uq

universe u

variable {I : Type u} {C : CartanDatum I} {w : List I}

variable (C w) in
/-- The height of the root of a coordinate. -/
def rootHeight (j : Fin w.length) : ℕ :=
  (Finsupp.degree (C.wordRoot w j)).toNat

/-- The class of a monomial in the `y_r` and `z` is zero on the other side. -/
theorem linCoordinates_neg_side (a : Fin w.length → ℕ) (μ : I →₀ ℤ) :
    (linCoordinates ℂ (Fin w.length) I (Fin w.length) (a, μ, (0 : Fin w.length → ℕ))).2.2 = 0 :=
  funext fun r => if_neg fun h => one_ne_zero
    (show (1 : ℕ) = 0 by simpa using (congrFun h.2 r).symm)

/-- The class of a monomial in `z` and the `x_r` is zero on the other side. -/
theorem linCoordinates_pos_side (μ : I →₀ ℤ) (b : Fin w.length → ℕ) :
    (linCoordinates ℂ (Fin w.length) I (Fin w.length) ((0 : Fin w.length → ℕ), μ, b)).1 = 0 :=
  funext fun r => if_neg fun h => one_ne_zero
    (show (1 : ℕ) = 0 by simpa using (congrFun h.1 r).symm)

variable [Fintype I] [DecidableEq I] {hC : C.IsFiniteType} {ζ : ℂˣ} {l : ℕ} {hl : 1 < l}
  {hodd : Odd l} {hd : ∀ i, l.Coprime (C.d i)} {hζ : IsPrimitiveRoot (ζ : ℂ) l}
  {hw : C.IsLongestWord w}
  {Δ : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) →ₐ[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
        AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}

include hw in
omit [Fintype I] [DecidableEq I] in
/-- Heights of roots are positive. -/
theorem rootHeight_pos (j : Fin w.length) : 0 < rootHeight C w j := by
  have h : (0 : I →₀ ℤ) < C.wordRoot w j :=
    lt_of_le_of_ne (CartanDatum.IsReducedWord.wordRoot_nonneg C hw.1 j)
      (C.wordRoot_ne_zero w j).symm
  have := CartanDatum.degree_pos h
  simp only [rootHeight]
  omega

include hw in
omit [Fintype I] [DecidableEq I] in
/-- The weight of an exponent is the height of its degree. -/
theorem weight_rootHeight (a : Fin w.length →₀ ℕ) :
    ((Finsupp.weight (rootHeight C w) a : ℕ) : ℤ) = Finsupp.degree (posWeight C w ⇑a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp [Finsupp.coe_add, ha, hb]
  | single r n =>
    have := rootHeight_pos (hw := hw) r
    rw [Finsupp.weight_single, Finsupp.single_eq_pi_single, posWeight_single, map_nsmul,
      smul_eq_mul, Nat.cast_mul, nsmul_eq_mul, rootHeight,
      Int.toNat_of_nonneg (by simp only [rootHeight] at this; omega)]

variable (hε : ∀ f, contractRight (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)

variable (hC hl hodd hd hζ hw) in
/-- The translation by a tangent vector. -/
def translationMap : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
    Derivation ℂ (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))
      (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))) where
  toFun d := translation Δ lin_mul hε (tangentFunctional hC hl hodd hd hζ hw d)
  map_add' d d' := by rw [map_add, translation_add]
  map_smul' c d := by rw [map_smul, translation_smul, RingHom.id_apply]

/-- A translation takes `f` into a subspace if it does so for the terms of `Δ f`. -/
theorem translationMap_mem {d : Matrix.ToLieAlgebra ℂ C.cartan}
    {f : AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ))}
    {W : Submodule ℂ (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))}
    {G : Set (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)) ⊗[ℂ]
      AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))}
    (hf : Δ f ∈ Submodule.span ℂ G)
    (hG : ∀ X ∈ G, contractRight (tangentFunctional hC hl hodd hd hζ hw d ∘ₗ
      lin ℂ (Fin w.length) I (Fin w.length)) X ∈ W) :
    translationMap hC hl hodd hd hζ hw hε d f ∈ W :=
  (Submodule.map_span_le _ _ _).2 hG (Submodule.mem_map_of_mem hf)

variable
  (hz : ∀ μ : I →₀ ℤ, Δ (AddMonoidAlgebra.single (0, μ, 0) 1) =
    AddMonoidAlgebra.single (0, μ, 0) 1 ⊗ₜ AddMonoidAlgebra.single (0, μ, 0) 1)
  (hneg : ∀ a : Fin w.length → ℕ, Δ (AddMonoidAlgebra.single (a, 0, 0) 1) ∈ Submodule.span ℂ
    {X | ∃ a₁ a₂, posWeight C w a₁ + posWeight C w a₂ = posWeight C w a ∧
      X = AddMonoidAlgebra.single (a₁, -posWeight C w a₂, 0) 1 ⊗ₜ
        AddMonoidAlgebra.single (a₂, 0, 0) 1})
  (hpos : ∀ b : Fin w.length → ℕ, Δ (posMonomial ℂ w b) ∈ Submodule.span ℂ
    {X | ∃ b₁ b₂, posWeight C w b₁ + posWeight C w b₂ = posWeight C w b ∧
      X = AddMonoidAlgebra.single (0, 0, b₁) 1 ⊗ₜ
        AddMonoidAlgebra.single (0, posWeight C w b₁, b₂) 1})

include hz in
/-- A translation on a torus monomial. -/
theorem translationMap_torus (d : Matrix.ToLieAlgebra ℂ C.cartan) (μ : I →₀ ℤ) :
    translationMap hC hl hodd hd hζ hw hε d (AddMonoidAlgebra.single (0, μ, 0) 1) =
      tangentFunctional hC hl hodd hd hζ hw d (torusVector ℂ w μ) •
        AddMonoidAlgebra.single (0, μ, 0) 1 := by
  rw [← lin_single_torus]
  show contractRight _ (Δ _) = _
  rw [hz, contractRight_tmul, LinearMap.comp_apply]

include hz hneg in
/-- A translation on a monomial in the `y_r z ^ β_r`. -/
theorem translationMap_twisted_mem (d : Matrix.ToLieAlgebra ℂ C.cartan) (a : Fin w.length → ℕ)
    {W : Submodule ℂ (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))}
    (h : ∀ a₁ a₂, posWeight C w a₁ + posWeight C w a₂ = posWeight C w a →
      tangentFunctional hC hl hodd hd hζ hw d
        (linCoordinates ℂ (Fin w.length) I (Fin w.length) (a₂, posWeight C w a, 0)) ≠ 0 →
      AddMonoidAlgebra.single (a₁, posWeight C w a₁, 0) 1 ∈ W) :
    translationMap hC hl hodd hd hζ hw hε d
      (AddMonoidAlgebra.single (a, posWeight C w a, 0) 1) ∈ W := by
  set Z := AddMonoidAlgebra.single ((0 : Fin w.length → ℕ), posWeight C w a,
    (0 : Fin w.length → ℕ)) (1 : ℂ)
  refine translationMap_mem hε (G := (· * (Z ⊗ₜ[ℂ] Z)) '' {X | ∃ a₁ a₂,
    posWeight C w a₁ + posWeight C w a₂ = posWeight C w a ∧
      X = AddMonoidAlgebra.single (a₁, -posWeight C w a₂, 0) 1 ⊗ₜ
        AddMonoidAlgebra.single (a₂, 0, 0) 1}) ?_ ?_
  · have e : AddMonoidAlgebra.single (a, posWeight C w a, (0 : Fin w.length → ℕ)) (1 : ℂ) =
        AddMonoidAlgebra.single (a, 0, 0) 1 * Z := by
      simp [Z, AddMonoidAlgebra.single_mul_single]
    rw [e, map_mul, hz]
    exact Submodule.span_image (LinearMap.mulRight ℂ (Z ⊗ₜ[ℂ] Z)) ▸
      Submodule.mem_map_of_mem (hneg a)
  · rintro _ ⟨_, ⟨a₁, a₂, ha, rfl⟩, rfl⟩
    simp only [Z, Algebra.TensorProduct.tmul_mul_tmul, AddMonoidAlgebra.single_mul_single,
      Prod.mk_add_mk, add_zero, zero_add, mul_one, contractRight_tmul, LinearMap.comp_apply,
      lin_single, one_smul]
    rw [← ha, neg_add_eq_sub, add_sub_cancel_right, ha]
    by_cases hne : tangentFunctional hC hl hodd hd hζ hw d
        (linCoordinates ℂ (Fin w.length) I (Fin w.length) (a₂, posWeight C w a, 0)) = 0
    · rw [hne, zero_smul]
      exact zero_mem W
    · exact W.smul_mem _ (h a₁ a₂ ha hne)

include hpos in
/-- A translation on a monomial in the `x_r`. -/
theorem translationMap_posMonomial_mem (d : Matrix.ToLieAlgebra ℂ C.cartan)
    (b : Fin w.length → ℕ)
    {W : Submodule ℂ (AddMonoidAlgebra ℂ ((Fin w.length → ℕ) × (I →₀ ℤ) × (Fin w.length → ℕ)))}
    (h : ∀ b₁ b₂, posWeight C w b₁ + posWeight C w b₂ = posWeight C w b →
      tangentFunctional hC hl hodd hd hζ hw d
        (linCoordinates ℂ (Fin w.length) I (Fin w.length) (0, posWeight C w b₁, b₂)) ≠ 0 →
      posMonomial ℂ w b₁ ∈ W) :
    translationMap hC hl hodd hd hζ hw hε d (posMonomial ℂ w b) ∈ W := by
  refine translationMap_mem hε (hpos b) ?_
  rintro _ ⟨b₁, b₂, hb, rfl⟩
  rw [contractRight_tmul, LinearMap.comp_apply, lin_single, one_smul]
  by_cases hne : tangentFunctional hC hl hodd hd hζ hw d
      (linCoordinates ℂ (Fin w.length) I (Fin w.length) (0, posWeight C w b₁, b₂)) = 0
  · rw [hne, zero_smul]
    exact zero_mem W
  · exact W.smul_mem _ (h b₁ b₂ hb hne)

include hz hneg in
/-- Translations preserve the polynomials in the `y_r z ^ β_r`. -/
theorem translationMap_twistedEmbed_X_mem (d : Matrix.ToLieAlgebra ℂ C.cartan)
    (j : Fin w.length) :
    translationMap hC hl hodd hd hζ hw hε d (twistedEmbed C w (X j)) ∈
      (twistedEmbed C w).range := by
  have e : twistedEmbed C w (X j) =
      AddMonoidAlgebra.single (Pi.single j 1, posWeight C w (Pi.single j 1), 0) 1 := by
    simp [twistedEmbed, posWeight_single]
  rw [e]
  exact translationMap_twisted_mem hε hz hneg d _
    (W := Subalgebra.toSubmodule (twistedEmbed C w).range)
    fun a₁ _ _ _ => single_mem_range_twistedEmbed C w a₁ 1

include hpos in
/-- Translations preserve the polynomials in the `x_r`. -/
theorem translationMap_posEmbed_X_mem (d : Matrix.ToLieAlgebra ℂ C.cartan) (j : Fin w.length) :
    translationMap hC hl hodd hd hζ hw hε d (posEmbed w (X j)) ∈
      (posEmbed (I := I) w).range := by
  have e : posEmbed (I := I) w (X j) = posMonomial ℂ w (Pi.single j 1) := by
    simp [posEmbed, posMonomial]
  rw [e]
  exact translationMap_posMonomial_mem hε hpos d _
    (W := Subalgebra.toSubmodule (posEmbed (I := I) w).range)
    fun b₁ _ _ _ => posMonomial_mem_range_posEmbed w b₁

variable
  (hε' : ∀ f, contractLeft (aug ℂ (Fin w.length) I (Fin w.length)).toLinearMap (Δ f) = f)
  (hP : ∀ f g, Δ ((lCenterBracket hC hl hodd hd hζ hw).bracket f g) =
      (lCenterBracket hC hl hodd hd hζ hw).tensorBracket (Δ f) (Δ g))
  (hx : ∀ i r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inl r)) =
      rootCoordinate ℂ w (.inl r) ⊗ₜ AddMonoidAlgebra.single (0, Finsupp.single i 1, 0) 1 +
        1 ⊗ₜ rootCoordinate ℂ w (.inl r))
  (hy : ∀ i r, C.wordRoot w r = Finsupp.single i 1 → Δ (rootCoordinate ℂ w (.inr r)) =
      rootCoordinate ℂ w (.inr r) ⊗ₜ 1 +
        AddMonoidAlgebra.single (0, -Finsupp.single i 1, 0) 1 ⊗ₜ rootCoordinate ℂ w (.inr r))
  (hΔ : ∀ f, TensorProduct.assoc ℂ _ _ _ (Δ.toLinearMap.rTensor _ (Δ f)) =
      Δ.toLinearMap.lTensor _ (Δ f))
  {bp : Module.Basis (Fin w.length) ℂ (CartanMatrix.posNilradical C.cartan)}
  (hbp : ∀ i u, tangentFunctional hC hl hodd hd hζ hw
    (bp i : Matrix.ToLieAlgebra ℂ C.cartan) u = u.1 i)
  {bm : Module.Basis (Fin w.length) ℂ (CartanMatrix.negNilradical C.cartan)}
  (hbm : ∀ i u, tangentFunctional hC hl hodd hd hζ hw
    (-(bm i : Matrix.ToLieAlgebra ℂ C.cartan)) u = u.2.2 i)

include hε hz hneg hε' hP hx hy hΔ hbp

/-- **The Lie algebra of derivations of the first factor.** -/
theorem exists_posDerivations :
    ∃ ρ : CartanMatrix.posNilradical C.cartan →ₗ⁅ℂ⁆
        Derivation ℂ (MvPolynomial (Fin w.length) ℂ) (MvPolynomial (Fin w.length) ℂ),
      (∀ X f, twistedEmbed C w (ρ X f) = translationMap hC hl hodd hd hζ hw hε
        (X : Matrix.ToLieAlgebra ℂ C.cartan) (twistedEmbed C w f)) ∧
      (∀ i j, ∀ a ∈ (ρ (bp i) (X j)).support,
        Finsupp.weight (rootHeight C w) a + rootHeight C w i ≤ rootHeight C w j) ∧
      ∀ i j, constantCoeff (ρ (bp i) (X j)) = if i = j then 1 else 0 := by
  classical
  let D : CartanMatrix.posNilradical C.cartan →ₗ[ℂ] _ :=
    { toFun := fun x => translationMap hC hl hodd hd hζ hw hε (x : Matrix.ToLieAlgebra ℂ C.cartan)
      map_add' := fun x y => map_add _ _ _
      map_smul' := fun c x => map_smul _ _ _ }
  have hlie : ∀ x y f, D ⁅x, y⁆ (twistedEmbed C w f) = D x (D y (twistedEmbed C w f)) -
      D y (D x (twistedEmbed C w f)) := fun x y f => by
    refine Eq.symm ((translation_commutator hC hl hodd hd hζ hw hε hε' hP hx hy hΔ _ _ _).trans ?_)
    obtain ⟨a1, a2, a3⟩ := C.proj_of_mem_pos hC x.2
    obtain ⟨b1, b2, b3⟩ := C.proj_of_mem_pos hC y.2
    have e : dualBracket hC (x : Matrix.ToLieAlgebra ℂ C.cartan) y =
        ((⁅x, y⁆ : CartanMatrix.posNilradical C.cartan) : Matrix.ToLieAlgebra ℂ C.cartan) := by
      simp [dualBracket, CartanDatum.posHalf, CartanDatum.negHalf, a1, a2, a3, b1, b2, b3]
    rw [e]
    rfl
  refine ⟨pullLieHom (twistedEmbed_injective C w) D hlie
    fun x j => translationMap_twistedEmbed_X_mem hε hz hneg _ j,
    fun X f => apply_pullLieHom _ D _ _ X f, fun i j => ?_, fun i j => ?_⟩
  · intro a ha
    have key : translationMap hC hl hodd hd hζ hw hε (bp i : Matrix.ToLieAlgebra ℂ C.cartan)
        (twistedEmbed C w (X j)) ∈ (restrictSupport ℂ
          {a : Fin w.length →₀ ℕ | posWeight C w ⇑a + C.wordRoot w i = C.wordRoot w j}).map
            (twistedEmbed C w).toLinearMap := by
      have e : twistedEmbed C w (X j) =
          AddMonoidAlgebra.single (Pi.single j 1, posWeight C w (Pi.single j 1), 0) 1 := by
        simp [twistedEmbed, posWeight_single]
      rw [e]
      refine translationMap_twisted_mem hε hz hneg _ _ fun a₁ a₂ ha hne => ?_
      rw [hbp] at hne
      obtain ⟨rfl, -⟩ : a₂ = Pi.single i 1 ∧ (0 : Fin w.length → ℕ) = 0 := by
        by_contra h
        exact hne (if_neg h)
      refine ⟨monomial (Finsupp.equivFunOnFinite.symm a₁) 1, ?_,
        by simp [twistedEmbed_monomial]⟩
      intro b hb
      rw [Finset.mem_coe] at hb
      rw [Finset.mem_singleton.1 (support_monomial_subset hb)]
      simpa [posWeight_single] using ha
    rw [← show twistedEmbed C w _ = translationMap hC hl hodd hd hζ hw hε _ _ from
      apply_pullLieHom (twistedEmbed_injective C w) D hlie
        (fun x j => translationMap_twistedEmbed_X_mem hε hz hneg _ j) (bp i) (X j)] at key
    obtain ⟨g, hg, hgX⟩ := key
    rw [← twistedEmbed_injective C w hgX] at ha
    have h1 : posWeight C w ⇑a + C.wordRoot w i = C.wordRoot w j := hg ha
    have h2 := congrArg Finsupp.degree h1
    rw [map_add, ← weight_rootHeight (hw := hw)] at h2
    have hi := rootHeight_pos (hw := hw) i
    have hj := rootHeight_pos (hw := hw) j
    simp only [rootHeight] at hi hj ⊢
    omega
  · rw [← aug_twistedEmbed C w, apply_pullLieHom]
    show aug _ _ _ _ (translation Δ lin_mul hε _ _) = _
    rw [apply_translation lin_mul Δ hε hε', hbp, twistedEmbed, aeval_X, lin_single, one_smul]
    simp [linCoordinates, single_one_eq_single_one_iff, eq_comm]

omit hz hneg hbp
include hpos hbm

/-- **The Lie algebra of derivations of the second factor.** -/
theorem exists_negDerivations :
    ∃ ρ : CartanMatrix.negNilradical C.cartan →ₗ⁅ℂ⁆
        Derivation ℂ (MvPolynomial (Fin w.length) ℂ) (MvPolynomial (Fin w.length) ℂ),
      (∀ Y f, posEmbed w (ρ Y f) = translationMap hC hl hodd hd hζ hw hε
        (-(Y : Matrix.ToLieAlgebra ℂ C.cartan)) (posEmbed w f)) ∧
      (∀ i j, ∀ a ∈ (ρ (bm i) (X j)).support,
        Finsupp.weight (rootHeight C w) a + rootHeight C w i ≤ rootHeight C w j) ∧
      ∀ i j, constantCoeff (ρ (bm i) (X j)) = if i = j then 1 else 0 := by
  classical
  let D : CartanMatrix.negNilradical C.cartan →ₗ[ℂ] _ :=
    { toFun := fun x =>
        translationMap hC hl hodd hd hζ hw hε (-(x : Matrix.ToLieAlgebra ℂ C.cartan))
      map_add' := fun x y => by rw [← map_add, ← neg_add]; rfl
      map_smul' := fun c x => by rw [RingHom.id_apply, ← map_smul, smul_neg]; rfl }
  have hlie : ∀ x y f, D ⁅x, y⁆ (posEmbed w f) = D x (D y (posEmbed w f)) -
      D y (D x (posEmbed w f)) := fun x y f => by
    refine Eq.symm ((translation_commutator hC hl hodd hd hζ hw hε hε' hP hx hy hΔ _ _ _).trans ?_)
    obtain ⟨a1, a2, a3⟩ := C.proj_of_mem_neg hC x.2
    obtain ⟨b1, b2, b3⟩ := C.proj_of_mem_neg hC y.2
    have e : dualBracket hC (-(x : Matrix.ToLieAlgebra ℂ C.cartan)) (-y) =
        -((⁅x, y⁆ : CartanMatrix.negNilradical C.cartan) : Matrix.ToLieAlgebra ℂ C.cartan) := by
      simp [dualBracket, CartanDatum.posHalf, CartanDatum.negHalf, a1, a2, a3, b1, b2, b3]
    rw [e]
    rfl
  refine ⟨pullLieHom (posEmbed_injective w) D hlie
    fun x j => translationMap_posEmbed_X_mem hε hpos _ j,
    fun Y f => apply_pullLieHom _ D _ _ Y f, fun i j => ?_, fun i j => ?_⟩
  · intro a ha
    have key : translationMap hC hl hodd hd hζ hw hε (-(bm i : Matrix.ToLieAlgebra ℂ C.cartan))
        (posEmbed w (X j)) ∈ (restrictSupport ℂ
          {a : Fin w.length →₀ ℕ | posWeight C w ⇑a + C.wordRoot w i = C.wordRoot w j}).map
            (posEmbed (I := I) w).toLinearMap := by
      have e : posEmbed (I := I) w (X j) = posMonomial ℂ w (Pi.single j 1) := by
        simp [posEmbed, posMonomial]
      rw [e]
      refine translationMap_posMonomial_mem hε hpos _ _ fun b₁ b₂ hb hne => ?_
      rw [hbm] at hne
      obtain ⟨-, rfl⟩ : (0 : Fin w.length → ℕ) = 0 ∧ b₂ = Pi.single i 1 := by
        by_contra h
        exact hne (if_neg h)
      refine ⟨monomial (Finsupp.equivFunOnFinite.symm b₁) 1, ?_,
        by simp [posEmbed_monomial, posMonomial]⟩
      intro b hb'
      rw [Finset.mem_coe] at hb'
      rw [Finset.mem_singleton.1 (support_monomial_subset hb')]
      simpa [posWeight_single] using hb
    rw [← show posEmbed w _ = translationMap hC hl hodd hd hζ hw hε _ _ from
      apply_pullLieHom (posEmbed_injective w) D hlie
        (fun x j => translationMap_posEmbed_X_mem hε hpos _ j) (bm i) (X j)] at key
    obtain ⟨g, hg, hgX⟩ := key
    rw [← posEmbed_injective w hgX] at ha
    have h1 : posWeight C w ⇑a + C.wordRoot w i = C.wordRoot w j := hg ha
    have h2 := congrArg Finsupp.degree h1
    rw [map_add, ← weight_rootHeight (hw := hw)] at h2
    have hi := rootHeight_pos (hw := hw) i
    have hj := rootHeight_pos (hw := hw) j
    simp only [rootHeight] at hi hj ⊢
    omega
  · rw [← aug_posEmbed (I := I) w, apply_pullLieHom]
    show aug _ _ _ _ (translation Δ lin_mul hε _ _) = _
    rw [apply_translation lin_mul Δ hε hε']
    rw [hbm, posEmbed, aeval_X, lin_single, one_smul]
    simp [linCoordinates, single_one_eq_single_one_iff, eq_comm]

end Uq

end QuantumGroup
