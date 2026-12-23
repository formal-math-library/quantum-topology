/-
Tests for the bar involution of the idempotented quantum group.
-/
import Canon.QuantumGroup.IdempotentedBar
import Canon.QuantumGroup.IdempotentedForm
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.IdempotentedFormExists

/-!
# Tests for the bar involution `ψ` of `U̇`

* Values: `ψ` fixes every product of divided powers `E_w 1_λ` (`bar_divWord`), in particular the
  idempotents (`bar_one`), and `ψ (q x) = q⁻¹ ψ x` (`bar_indeterminate_smul`).
* Properties: `ψ` is an involution (`bar_bar`), it respects the product of `U̇`
  (`bar_comp`), it preserves the integral form `AU̇` (`bar_mem_integralForm`) and is there
  semilinear along `T ↦ T⁻¹` (`bar_laurent_smul`).
* Uniqueness: a map that is semilinear along `q ↦ q⁻¹` and fixes the products of generators is
  `ψ` (`eq_bar_of_fixes_words`).
* Rank one: `ψ` fixes the idempotents (`sl2_bar_one`), it is not the identity and not linear
  (`sl2_bar_ne_id`, `sl2_bar_not_linear`, and `sl2_rankOneFin_bar_not_linear` for `d = 1`).
* The semilinear form `⟨x, y⟩ = (ψ x, y)` of a Lusztig form `( , )` of `U̇`: the adjoint of a
  generator `u` is `τ(u) = ψ ρ(u)` (`bar_semilinear_adjoint`); on the products of the `E_i` it is
  `(ψ x, y)` for the form of `f` (`bar_semilinear_restrict_pos`); and `⟨x, y⟩ = ⟨ψ y, ψ x⟩`
  (`bar_semilinear_symm`).  Conjugating a Lusztig form by `ψ` turns the adjoints `ρ̄(u)` into
  `ρ(u) = ψ ρ̄ ψ (u)` (`bar_conj_adjoint`).
-/

namespace QuantumGroup

namespace Udot

open UdotOver

section General

variable {I : Type*} (C : CartanDatum I) {X : Type*} [AddCommGroup X] (α : I → X)
  (h : I → X →+ ℤ)

/-- The bar involution fixes every product of divided powers `E_w 1_lam`. -/
theorem bar_divWord (w : List (ℤˣ × I × ℕ)) (lam mu : X) (hw : lam + wtDiv α w = mu) :
    bar C α h lam mu (divWord C α h (RatFunc ℚ) indeterminate w lam mu hw) =
      divWord C α h (RatFunc ℚ) indeterminate w lam mu hw :=
  Subtype.ext ((barFrom_mkFrom C α h lam _).trans (congrArg _ (bar_divWordFree C w)))

/-- The bar involution fixes the idempotents `1_lam`. -/
theorem bar_one (lam : X) :
    bar C α h lam lam (one C α h (RatFunc ℚ) indeterminate lam) =
      one C α h (RatFunc ℚ) indeterminate lam :=
  Subtype.ext ((barFrom_mkFrom C α h lam _).trans (congrArg _ (map_one _)))

/-- The bar involution fixes the generators `E_i 1_lam` and `F_i 1_lam`, the classes of the
words of one letter. -/
theorem bar_letter (s : ℤˣ × I) (lam mu : X) (hs : lam + wt α [s] = mu) :
    bar C α h lam mu ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [s]),
        Submodule.subset_span ⟨[s], hs, rfl⟩⟩ =
      ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) [s]),
        Submodule.subset_span ⟨[s], hs, rfl⟩⟩ :=
  Subtype.ext ((barFrom_mkFrom C α h lam _).trans (congrArg _ (bar_word [s])))

/-- The bar involution is antilinear: `ψ (f x) = f̄ ψ x`. -/
theorem bar_smul (lam mu : X) (c : RatFunc ℚ) (x : Hom C α h lam mu) :
    bar C α h lam mu (c • x) = ratFuncBar c • bar C α h lam mu x :=
  (bar C α h lam mu).map_smulₛₗ c x

/-- The bar involution turns multiplication by `q` into multiplication by `q⁻¹`. -/
theorem bar_indeterminate_smul (lam mu : X) (x : Hom C α h lam mu) :
    bar C α h lam mu ((RatFunc.X : RatFunc ℚ) • x) =
      (RatFunc.X : RatFunc ℚ)⁻¹ • bar C α h lam mu x := by
  rw [bar_smul, ratFuncBar_X]

/-- The bar involution is an involution. -/
theorem bar_bar (lam mu : X) (x : Hom C α h lam mu) :
    bar C α h lam mu (bar C α h lam mu x) = x := by
  obtain ⟨a, ha⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam x.1
  apply Subtype.ext
  change barFrom C α h lam (barFrom C α h lam x.1) = x.1
  rw [← ha, barFrom_mkFrom, barFrom_mkFrom, LusztigFree.bar_bar]

/-- On `U̇ 1_lam` the bar involution turns right multiplication by `y` into right multiplication
by the bar of `y`. -/
theorem barFrom_mulFrom (lam mu : X) (y : From C α h (RatFunc ℚ) indeterminate lam)
    (hy : y ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (x : From C α h (RatFunc ℚ) indeterminate mu) :
    barFrom C α h lam (mulFrom C α h (RatFunc ℚ) indeterminate lam mu y hy x) =
      mulFrom C α h (RatFunc ℚ) indeterminate lam mu (barFrom C α h lam y)
        (barFrom_mem C α h lam mu hy) (barFrom C α h mu x) := by
  obtain ⟨a, rfl⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate mu x
  obtain ⟨b, rfl⟩ := mkFrom_surjective C α h (RatFunc ℚ) indeterminate lam y
  change barFrom C α h lam (a • mkFrom C α h (RatFunc ℚ) indeterminate lam b) =
    LusztigFree.bar a • barFrom C α h lam (mkFrom C α h (RatFunc ℚ) indeterminate lam b)
  rw [smul_mkFrom, barFrom_mkFrom, barFrom_mkFrom, smul_mkFrom, map_mul]

/-- The bar involution respects the product of `U̇`: `ψ (x y) = ψ x ψ y`. -/
theorem bar_comp (lam mu nu : X) (x : Hom C α h mu nu) (y : Hom C α h lam mu) :
    bar C α h lam nu (comp C α h (RatFunc ℚ) indeterminate lam mu nu x y) =
      comp C α h (RatFunc ℚ) indeterminate lam mu nu (bar C α h mu nu x)
        (bar C α h lam mu y) :=
  Subtype.ext (barFrom_mulFrom C α h lam mu y.1 y.2 x.1)

/-- The bar involution of `ℚ(q)` on the values of Laurent polynomials: it is the substitution
`T ↦ T⁻¹`. -/
theorem ratFuncBar_laurentEval (c : LaurentPolynomial ℤ) :
    ratFuncBar (laurentEval (RatFunc ℚ) indeterminate c) =
      laurentEval (RatFunc ℚ) indeterminate (LaurentPolynomial.invert c) := by
  induction c using LaurentPolynomial.induction_on' with
  | add p q hp hq => rw [map_add, map_add, hp, hq, map_add, map_add]
  | C_mul_T n a =>
    simp only [map_mul, LaurentPolynomial.invert_C, LaurentPolynomial.invert_T, laurentEval_C,
      laurentEval_T, map_intCast]
    congr 1
    simp [indeterminate]

/-- On the integral form the bar involution is semilinear along `T ↦ T⁻¹`. -/
theorem bar_laurent_smul (lam mu : X) (c : LaurentPolynomial ℤ) (x : Hom C α h lam mu) :
    bar C α h lam mu (c • x) = LaurentPolynomial.invert c • bar C α h lam mu x :=
  (bar_smul C α h lam mu (laurentEval (RatFunc ℚ) indeterminate c) x).trans
    (congrArg (fun r : RatFunc ℚ => r • bar C α h lam mu x) (ratFuncBar_laurentEval c))

/-- The bar involution preserves the integral form `AU̇`. -/
theorem bar_mem_integralForm (lam mu : X) {x : Hom C α h lam mu}
    (hx : x ∈ AUdotOver.homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    bar C α h lam mu x ∈ AUdotOver.homSubmodule C α h (RatFunc ℚ) indeterminate lam mu := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w, hw, rfl⟩ := hx
    rw [bar_divWord]
    exact Submodule.subset_span ⟨w, hw, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have h1 := bar_laurent_smul C α h lam mu c x
    exact h1 ▸ Submodule.smul_mem _ _ hx

/-- The bar involution fixes the class of every word in the generators. -/
theorem bar_wordClass (lam mu : X) (v : List (ℤˣ × I)) (hv : lam + wt α v = mu) :
    bar C α h lam mu ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) v),
        Submodule.subset_span ⟨v, hv, rfl⟩⟩ =
      ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) v),
        Submodule.subset_span ⟨v, hv, rfl⟩⟩ :=
  Subtype.ext ((barFrom_mkFrom C α h lam _).trans
    (congrArg (mkFrom C α h (RatFunc ℚ) indeterminate lam) (bar_word v)))

/-- The bar involution is the only map that is semilinear along `q ↦ q⁻¹` and fixes the products
`E_{±i₁} ⋯ E_{±iₘ} 1_lam` of generators. -/
theorem eq_bar_of_fixes_words (lam mu : X) (f : Hom C α h lam mu →ₛₗ[ratFuncBar] Hom C α h lam mu)
    (hf : ∀ (v : List (ℤˣ × I)) (hv : lam + wt α v = mu),
      f ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) v),
          Submodule.subset_span ⟨v, hv, rfl⟩⟩ =
        ⟨mkFrom C α h (RatFunc ℚ) indeterminate lam (word (RatFunc ℚ) v),
          Submodule.subset_span ⟨v, hv, rfl⟩⟩) :
    f = bar C α h lam mu := by
  have key : ∀ (x : From C α h (RatFunc ℚ) indeterminate lam)
      (hx : x ∈ homSubmodule C α h (RatFunc ℚ) indeterminate lam mu),
      f ⟨x, hx⟩ = bar C α h lam mu ⟨x, hx⟩ := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, hv, rfl⟩ := hx
      exact (hf v hv).trans (bar_wordClass C α h lam mu v hv).symm
    | zero => exact (map_zero f).trans (map_zero (bar C α h lam mu)).symm
    | add x y hx hy ihx ihy =>
      exact (map_add f ⟨x, hx⟩ ⟨y, hy⟩).trans ((congrArg₂ (· + ·) ihx ihy).trans
        (map_add (bar C α h lam mu) ⟨x, hx⟩ ⟨y, hy⟩).symm)
    | smul c x hx ihx =>
      exact (f.map_smulₛₗ c ⟨x, hx⟩).trans ((congrArg (ratFuncBar c • ·) ihx).trans
        ((bar C α h lam mu).map_smulₛₗ c ⟨x, hx⟩).symm)
  exact LinearMap.ext fun x => key x.1 x.2

end General

section RankOne

variable (C : CartanDatum (Fin 1))

/-- In rank one the bar involution fixes the idempotents `1_lam`. -/
theorem sl2_bar_one (lam : ℤ) :
    bar C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam
        (one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ) indeterminate lam) =
      one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ) indeterminate lam :=
  bar_one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam

/-- In rank one the bar involution moves `q 1_lam` to `q⁻¹ 1_lam`, a different element: it is
not the identity. -/
theorem sl2_bar_ne_id (lam : ℤ)
    (e : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam)
    (he : e = one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ) indeterminate lam) :
    bar C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam ((RatFunc.X : RatFunc ℚ) • e) =
        (RatFunc.X : RatFunc ℚ)⁻¹ • e ∧
      (RatFunc.X : RatFunc ℚ)⁻¹ • e ≠ (RatFunc.X : RatFunc ℚ) • e := by
  have hbar : bar C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam e = e := by
    rw [he]
    exact bar_one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam
  have hne : e ≠ 0 := by
    rw [he]
    exact rankOne_one_ne_zero _ C lam
  refine ⟨by rw [bar_indeterminate_smul, hbar], fun h0 => ?_⟩
  have h1 : ((RatFunc.X : RatFunc ℚ)⁻¹ - RatFunc.X) • e = 0 := by
    rw [sub_smul, h0, sub_self]
  rcases smul_eq_zero.1 h1 with h2 | h2
  · have hX : (RatFunc.X : RatFunc ℚ) ≠ 0 := RatFunc.X_ne_zero
    have h4 : (RatFunc.X : RatFunc ℚ)⁻¹ = RatFunc.X := sub_eq_zero.1 h2
    have h5 : (RatFunc.X : RatFunc ℚ) * RatFunc.X = 1 := by
      nth_rewrite 1 [← h4]
      exact inv_mul_cancel₀ hX
    have h6 : indeterminate ^ (2 : ℤ) = 1 := by
      apply Units.ext
      rw [zpow_two, Units.val_mul, Units.val_one]
      exact h5
    exact absurd (ratFuncX_zpow_eq_one 2 h6) (by norm_num)
  · exact hne h2

/-- In rank one the bar involution is not linear over `ℚ(q)`. -/
theorem sl2_bar_not_linear (lam : ℤ) :
    ¬ ∀ (c : RatFunc ℚ) (x : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam),
      bar C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam (c • x) =
        c • bar C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam x := by
  intro hlin
  have key : ∀ e : Hom C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam,
      e = one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) (RatFunc ℚ) indeterminate lam →
      False := by
    intro e he
    obtain ⟨h1, h2⟩ := sl2_bar_ne_id C lam e he
    apply h2
    rw [← h1, hlin, he]
    exact congrArg _ (bar_one C (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam)
  exact key _ rfl

/-- For the Cartan datum of `sl₂` with `d = 1` the bar involution is not linear over `ℚ(q)` on
any of the spaces `1_lam U̇ 1_lam`. -/
theorem sl2_rankOneFin_bar_not_linear (lam : ℤ) :
    ¬ ∀ (c : RatFunc ℚ)
      (x : Hom (CartanDatum.rankOneFin 0) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam),
      bar (CartanDatum.rankOneFin 0) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam
          (c • x) =
        c • bar (CartanDatum.rankOneFin 0) (fun _ => (2 : ℤ)) (fun _ => AddMonoidHom.id ℤ) lam lam
          x :=
  sl2_bar_not_linear (CartanDatum.rankOneFin 0) lam

end RankOne

section SemilinearForm

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X}
  {h : I → X →+ ℤ}

/-- The adjoint of a generator for the semilinear form `⟨x, y⟩ = (ψ x, y)` of a Lusztig form:
`⟨E_{e i} x, y⟩ = q_i ^ (-1 - e ⟨h_i, mu⟩) ⟨x, E_{-e i} y⟩` for `x` of left weight `mu`.  This is
`⟨u x, y⟩ = ⟨x, τ(u) y⟩` for the antilinear antiautomorphism `τ = ψ ρ` with
`τ(E_i) = q_i⁻¹ K̃_{-i} F_i` and `τ(F_i) = q_i⁻¹ K̃_i E_i`. -/
theorem bar_semilinear_adjoint {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    B lam mu' (bar C α h lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x)) y =
      (RatFunc.X : RatFunc ℚ) ^ (-(C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        B lam mu (bar C α h lam mu x) (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
          (wordClass C α h mu' mu [(-e, i)] hs') y) := by
  have h1 : bar C α h lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
      (wordClass C α h mu mu' [(e, i)] hs) x) =
      comp C α h (RatFunc ℚ) indeterminate lam mu mu' (wordClass C α h mu mu' [(e, i)] hs)
        (bar C α h lam mu x) :=
    (bar_comp C α h lam mu mu' _ x).trans
      (congrArg (fun z => comp C α h (RatFunc ℚ) indeterminate lam mu mu' z (bar C α h lam mu x))
        (bar_wordClass C α h mu mu' [(e, i)] hs))
  rw [h1]
  exact hB.adjoint e i lam mu mu' hs hs' (bar C α h lam mu x) y

/-- `ρ̄ = ψ ρ ψ`: for the form `(x, y) ↦ (ψ x, ψ y)‾` conjugate to a Lusztig form, the adjoint of
`E_{e i}` on `x` of left weight `mu` is `q_i ^ (1 + e ⟨h_i, mu⟩) E_{-e i}`, that is `ρ(u)` with
`ρ(E_i) = q_i K̃_i F_i` and `ρ(F_i) = q_i K̃_{-i} E_i`, where the adjoint for the Lusztig form
itself is `ρ̄(u)`. -/
theorem bar_conj_adjoint {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (e : ℤˣ) (i : I) (lam mu mu' : X)
    (hs : mu + wt α [(e, i)] = mu') (hs' : mu' + wt α [(-e, i)] = mu)
    (x : Hom C α h lam mu) (y : Hom C α h lam mu') :
    ratFuncBar (B lam mu' (bar C α h lam mu' (comp C α h (RatFunc ℚ) indeterminate lam mu mu'
        (wordClass C α h mu mu' [(e, i)] hs) x)) (bar C α h lam mu' y)) =
      (RatFunc.X : RatFunc ℚ) ^ ((C.d i : ℤ) * (1 + (e : ℤ) * h i mu)) *
        ratFuncBar (B lam mu (bar C α h lam mu x) (bar C α h lam mu
          (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
            (wordClass C α h mu' mu [(-e, i)] hs') y))) := by
  have h2 : bar C α h lam mu (comp C α h (RatFunc ℚ) indeterminate lam mu' mu
      (wordClass C α h mu' mu [(-e, i)] hs') y) =
      comp C α h (RatFunc ℚ) indeterminate lam mu' mu (wordClass C α h mu' mu [(-e, i)] hs')
        (bar C α h lam mu' y) :=
    (bar_comp C α h lam mu' mu _ y).trans
      (congrArg (fun z => comp C α h (RatFunc ℚ) indeterminate lam mu' mu z (bar C α h lam mu' y))
        (bar_wordClass C α h mu' mu [(-e, i)] hs'))
  rw [h2, bar_semilinear_adjoint hB e i lam mu mu' hs hs' x (bar C α h lam mu' y), map_mul,
    map_zpow₀, ratFuncBar_X, inv_zpow, ← zpow_neg]
  congr 2
  ring

/-- The semilinear form on the products of the `E_i`:
`⟨x⁺ 1_lam, y⁺ 1_lam⟩ = (ψ x, y)` for elements `x`, `y` of the free algebra on the `θ_i`, where
`x⁺` replaces every `θ_i` by `E_i` and `(ψ x, y)` is the value of Lusztig's form of the algebra
`f` on the bar of `x` and `y`. -/
theorem bar_semilinear_restrict_pos (hα : ∀ i j, h i (α j) = C.cartan i j) {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (a b : FreeAlgebra (RatFunc ℚ) I)
    (ha : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu)
    (hb : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) b) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu) :
    B lam mu (bar C α h lam mu ⟨_, ha⟩) ⟨_, hb⟩ = LusztigFree.form C (LusztigFree.bar a) b := by
  have h1 : barFrom C α h lam (mkFrom C α h (RatFunc ℚ) indeterminate lam
      (FreeAlgebra.lift (RatFunc ℚ) (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) a)) =
      mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
        (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) (LusztigFree.bar a)) :=
    (barFrom_mkFrom C α h lam _).trans (congrArg _ (bar_lift_ι 1 a))
  have ha' : mkFrom C α h (RatFunc ℚ) indeterminate lam (FreeAlgebra.lift (RatFunc ℚ)
      (fun i => FreeAlgebra.ι (RatFunc ℚ) ((1 : ℤˣ), i)) (LusztigFree.bar a)) ∈
      homSubmodule C α h (RatFunc ℚ) indeterminate lam mu :=
    h1 ▸ barFrom_mem C α h lam mu ha
  have h2 : bar C α h lam mu ⟨_, ha⟩ = ⟨_, ha'⟩ := Subtype.ext h1
  rw [h2, hB.eq_lusztigForm hα]
  exact lusztigForm_pos C α h hα lam mu (LusztigFree.bar a) b ha' hb

/-- The semilinear form `⟨x, y⟩ = (ψ x, y)` of a Lusztig form satisfies
`⟨x, y⟩ = ⟨ψ y, ψ x⟩`. -/
theorem bar_semilinear_symm {B : ∀ lam mu : X,
    Hom C α h lam mu →ₗ[RatFunc ℚ] Hom C α h lam mu →ₗ[RatFunc ℚ] RatFunc ℚ}
    (hB : IsLusztigForm C α h B) (lam mu : X) (x y : Hom C α h lam mu) :
    B lam mu (bar C α h lam mu x) y =
      B lam mu (bar C α h lam mu (bar C α h lam mu y)) (bar C α h lam mu x) := by
  rw [bar_bar]
  exact hB.symm lam mu _ _

end SemilinearForm

end Udot

end QuantumGroup
