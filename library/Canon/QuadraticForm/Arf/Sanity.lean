import Canon.QuadraticForm.Arf
import Canon.Lemmas.FurtherNotions.ArfInvariant
import Canon.Lemmas.QuadraticForm.SignedCount
import Mathlib.LinearAlgebra.QuadraticForm.Prod
import Mathlib.LinearAlgebra.QuadraticForm.Radical
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for the Arf invariant of a quadratic form over `ZMod 2`

Values on explicit forms (among them the forms `x ↦ xᵀ A x` of Seifert matrices `A` of the
trefoil, the figure-eight knot, the knot `6₁`, the Hopf link, an unlink and the torus link
`T(2,4)` with its two orientations), and the properties that identify
`QuadraticForm.arfInvariant` with the classical invariant: the formula over a symplectic basis,
the passage to the quotient by the radical of the polar form, the value `⊤` exactly for the
forms that are not proper, additivity for orthogonal sums, invariance under isometries, and the
classification: the dimension of the space, the dimension of the radical of the polar form and
the Arf invariant determine the form up to isometry.
-/

namespace QuadraticForm

namespace ArfSanity

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]

/-! ### Values -/

/-- The hyperbolic plane `x y`: three zeros and a single one. -/
theorem arfInvariant_hyperbolicPlane :
    arfInvariant (Matrix.toQuadraticForm' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The plane `x² + x y + y²`, which is `1` on every nonzero vector. -/
theorem arfInvariant_anisotropicPlane :
    arfInvariant (Matrix.toQuadraticForm' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2))) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The form `x²` on a line is not proper: its polar form vanishes and it is `1` at `1`. -/
theorem arfInvariant_sq :
    arfInvariant (QuadraticMap.sq : QuadraticForm (ZMod 2) (ZMod 2)) = ⊤ := by
  decide

/-- The form on the zero space, for instance that of a disc bounded by an unknot. -/
theorem arfInvariant_empty :
    arfInvariant (Matrix.toQuadraticForm' (0 : Matrix (Fin 0) (Fin 0) (ZMod 2))) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[-1, 1], [0, -1]]` of a trefoil. -/
theorem arfInvariant_trefoil :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![-1, 1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 2))) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[1, -1], [0, -1]]` of the figure-eight knot. -/
theorem arfInvariant_figureEight :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![1, -1; 0, -1] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 2))) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[1, 1], [0, -2]]` of the knot `6₁`. -/
theorem arfInvariant_stevedore :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![1, 1; 0, -2] : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ZMod 2))) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[-1]]` of a Hopf link, which is not a proper link. -/
theorem arfInvariant_hopfLink :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![-1] : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ZMod 2))) = ⊤ := by
  decide

/-- The Seifert matrix `[[0]]` of an unlink of two components, from an untwisted annulus. -/
theorem arfInvariant_unlink :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![0] : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ZMod 2))) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- A Seifert matrix of the torus link `T(2,4)` with parallel strands: a proper form with a
radical of dimension one. -/
theorem arfInvariant_torusLinkTwoFour :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![-1, 1, 0; 0, -1, 1; 0, 0, -1] : Matrix (Fin 3) (Fin 3) ℤ).map
        (Int.cast : ℤ → ZMod 2))) = ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The Seifert matrix `[[-2]]` of the torus link `T(2,4)` with one component reversed, from an
annulus with two full twists: the value depends on the orientation. -/
theorem arfInvariant_torusLinkTwoFour_reversed :
    arfInvariant (Matrix.toQuadraticForm'
      ((!![-2] : Matrix (Fin 1) (Fin 1) ℤ).map (Int.cast : ℤ → ZMod 2))) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  decide

/-- The zero form has Arf invariant `0` on every space. -/
theorem arfInvariant_zero : arfInvariant (0 : QuadraticForm (ZMod 2) V) =
    ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  have h : signedCount (0 : QuadraticForm (ZMod 2) V) = Fintype.card V := by
    simp [signedCount, zmodTwoSign_zero]
  have hV : (0 : ℤ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  exact (majority_eq_signClass _).trans (by rw [h, signClass_of_pos hV])

/-! ### The forms without an Arf invariant in `ZMod 2` -/

/-- The value is `⊤` exactly when the form is not proper: some vector of the radical of the polar
form has value `1`. -/
theorem arfInvariant_eq_top_iff (Q : QuadraticForm (ZMod 2) V) :
    arfInvariant Q = ⊤ ↔ ∃ r, (∀ v, QuadraticMap.polar Q r v = 0) ∧ Q r = 1 :=
  ((majority_eq_signClass Q).congr_left).trans
    (signClass_eq_top_iff.trans (signedCount_eq_zero_iff Q))

/-- A form that vanishes on the radical of its polar form has an Arf invariant in `ZMod 2`. -/
theorem arfInvariant_ne_top_of_proper (Q : QuadraticForm (ZMod 2) V)
    (h : ∀ r, (∀ v, QuadraticMap.polar Q r v = 0) → Q r = 0) :
    ∃ a : ZMod 2, arfInvariant Q = a := by
  refine WithTop.ne_top_iff_exists.mp (fun htop => ?_) |>.imp fun a ha => ha.symm
  obtain ⟨r, hr, hQr⟩ := (arfInvariant_eq_top_iff Q).mp htop
  rw [h r hr] at hQr
  exact zero_ne_one hQr

/-- For a proper form the excess of the zeros over the ones has square the number of vectors
times the number of vectors of the radical of the polar form. -/
theorem sq_card_sub_card_of_proper (Q : QuadraticForm (ZMod 2) V)
    [DecidablePred fun u : V => ∀ v, QuadraticMap.polar Q u v = 0]
    (h : ∀ r, (∀ v, QuadraticMap.polar Q r v = 0) → Q r = 0) :
    (((Finset.univ.filter fun v => Q v = 0).card : ℤ) -
      ((Finset.univ.filter fun v => Q v = 1).card : ℤ)) ^ 2 =
      Fintype.card V *
        (Finset.univ.filter (fun u : V => ∀ v, QuadraticMap.polar Q u v = 0)).card := by
  rw [← signedCount_eq_card_sub_card]
  exact signedCount_sq_of_proper Q h

/-! ### The classical formula -/

/-- The Arf invariant is the sum of the products `Q (a i) * Q (b i)` over any symplectic basis
`a 1, b 1, …, a n, b n` of the polar form. -/
theorem arfInvariant_of_symplecticBasis {n : ℕ} (Q : QuadraticForm (ZMod 2) V)
    (B : Module.Basis (Fin n ⊕ Fin n) (ZMod 2) V)
    (haa : ∀ i j, QuadraticMap.polar Q (B (Sum.inl i)) (B (Sum.inl j)) = 0)
    (hbb : ∀ i j, QuadraticMap.polar Q (B (Sum.inr i)) (B (Sum.inr j)) = 0)
    (hab : ∀ i j, QuadraticMap.polar Q (B (Sum.inl i)) (B (Sum.inr j)) =
      if i = j then 1 else 0) :
    arfInvariant Q =
      ((∑ i, Q (B (Sum.inl i)) * Q (B (Sum.inr i)) : ZMod 2) : WithTop (ZMod 2)) := by
  refine (majority_eq_signClass Q).trans ?_
  rw [signedCount_of_symplecticBasis Q B haa hbb hab]
  exact signClass_pos_mul_zmodTwoSign (by positivity) _

/-! ### The quotient by the radical -/

/-- The Arf invariant does not change when a submodule of the radical is divided out. -/
theorem arfInvariant_lift (Q : QuadraticForm (ZMod 2) V) (N : Submodule (ZMod 2) V)
    (hN : N ≤ Q.radical) [Fintype (V ⧸ N)] : arfInvariant (Q.lift N hN) = arfInvariant Q := by
  refine (majority_eq_signClass _).trans (Eq.trans ?_ (majority_eq_signClass Q).symm)
  rw [signedCount_lift Q N hN]
  refine (signClass_pos_mul ?_ _).symm
  exact_mod_cast Nat.card_pos

/-- For a proper form, the radical of the polar form lies in the radical of the form, and the
form induced on the quotient has a nondegenerate polar form and the same Arf invariant: the
invariant of a proper form is that of the nondegenerate form on the quotient. -/
theorem arfInvariant_lift_ker_polarBilin (Q : QuadraticForm (ZMod 2) V)
    (h : ∀ r, (∀ v, QuadraticMap.polar Q r v = 0) → Q r = 0)
    [Fintype (V ⧸ LinearMap.ker Q.polarBilin)] :
    ∃ hN : LinearMap.ker Q.polarBilin ≤ Q.radical,
      (∀ x, (∀ y, QuadraticMap.polar (Q.lift (LinearMap.ker Q.polarBilin) hN) x y = 0) →
        x = 0) ∧
      arfInvariant (Q.lift (LinearMap.ker Q.polarBilin) hN) = arfInvariant Q := by
  have hN : LinearMap.ker Q.polarBilin ≤ Q.radical := by
    intro r hr
    have hr' : ∀ v, QuadraticMap.polar Q r v = 0 := fun v => by
      rw [← QuadraticMap.polarBilin_apply_apply, LinearMap.mem_ker.mp hr,
        LinearMap.zero_apply]
    exact ⟨h r hr', LinearMap.mem_ker.mp hr⟩
  refine ⟨hN, ?_, arfInvariant_lift Q _ hN⟩
  intro x hx
  obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  rw [Submodule.Quotient.mk_eq_zero, LinearMap.mem_ker]
  ext v
  have := hx (Submodule.Quotient.mk v)
  rw [QuadraticMap.polar, ← Submodule.Quotient.mk_add, QuadraticMap.lift_mk,
    QuadraticMap.lift_mk, QuadraticMap.lift_mk] at this
  rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar, this, LinearMap.zero_apply]

/-- **The source's definition.** The value is the one Arf invariant of the form that is defined by
a symplectic basis of the quotient by the radical, and by `⊤` for a form that is not proper. -/
theorem isArfInvariant_iff_eq_arfInvariant (Q : QuadraticForm (ZMod 2) V) (r : WithTop (ZMod 2)) :
    FurtherNotions.IsArfInvariant Q r ↔ r = arfInvariant Q :=
  FurtherNotions.isArfInvariant_iff

/-! ### Additivity and invariance -/

/-- The Arf invariant is additive for orthogonal sums, a sum with a form that is not proper being
not proper. -/
theorem arfInvariant_prod {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (Q₁ : QuadraticForm (ZMod 2) V) (Q₂ : QuadraticForm (ZMod 2) W) :
    arfInvariant (Q₁.prod Q₂) = arfInvariant Q₁ + arfInvariant Q₂ := by
  refine (majority_eq_signClass _).trans ?_
  rw [signedCount_prod, signClass_mul]
  exact congrArg₂ _ (majority_eq_signClass Q₁).symm (majority_eq_signClass Q₂).symm

/-- Isometric forms have the same Arf invariant. -/
theorem arfInvariant_isometryEquiv {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    {Q₁ : QuadraticForm (ZMod 2) V} {Q₂ : QuadraticForm (ZMod 2) W}
    (e : QuadraticMap.IsometryEquiv Q₁ Q₂) : arfInvariant Q₁ = arfInvariant Q₂ := by
  refine (majority_eq_signClass Q₁).trans (Eq.trans ?_ (majority_eq_signClass Q₂).symm)
  rw [signedCount_congr Q₁ Q₂ e.toEquiv fun v => e.map_app v]

/-- A form that vanishes on a subspace `H` containing every vector orthogonal to `H`, such as a
metabolic form with its Lagrangian subspace, has Arf invariant `0`. -/
theorem arfInvariant_of_lagrangian (Q : QuadraticForm (ZMod 2) V) (H : Submodule (ZMod 2) V)
    (hQ : ∀ h ∈ H, Q h = 0) (hH : ∀ v, (∀ h ∈ H, QuadraticMap.polar Q v h = 0) → v ∈ H) :
    arfInvariant Q = ((0 : ZMod 2) : WithTop (ZMod 2)) := by
  refine (majority_eq_signClass Q).trans ?_
  rw [signedCount_of_lagrangian Q H hQ hH]
  exact signClass_of_pos (by exact_mod_cast Nat.card_pos)

/-- Two hyperbolic planes and two anisotropic planes have the same Arf invariant `0`, while a
hyperbolic plane plus an anisotropic plane has Arf invariant `1`. -/
theorem arfInvariant_prod_planes :
    arfInvariant
      ((Matrix.toQuadraticForm' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2))).prod
        (Matrix.toQuadraticForm' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)))) =
      ((0 : ZMod 2) : WithTop (ZMod 2)) ∧
    arfInvariant
      ((Matrix.toQuadraticForm' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2))).prod
        (Matrix.toQuadraticForm' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)))) =
      ((1 : ZMod 2) : WithTop (ZMod 2)) := by
  rw [arfInvariant_prod, arfInvariant_prod, arfInvariant_anisotropicPlane,
    arfInvariant_hyperbolicPlane]
  decide

/-! ### Classification -/

/-- Arf's classification: two forms with nondegenerate polar forms, on spaces with equally many
vectors, that have the same Arf invariant are isometric. -/
theorem nonempty_isometryEquiv_of_arfInvariant_eq {W : Type*} [AddCommGroup W]
    [Module (ZMod 2) W] [Fintype W] (Q : QuadraticForm (ZMod 2) V)
    (Q' : QuadraticForm (ZMod 2) W)
    (hQ : ∀ x, (∀ y, QuadraticMap.polar Q x y = 0) → x = 0)
    (hQ' : ∀ x, (∀ y, QuadraticMap.polar Q' x y = 0) → x = 0)
    (hcard : Fintype.card V = Fintype.card W) (h : arfInvariant Q = arfInvariant Q') :
    Nonempty (QuadraticMap.IsometryEquiv Q Q') := by
  have h1 : arfInvariant Q = signClass (signedCount Q) := majority_eq_signClass Q
  have h2 : arfInvariant Q' = signClass (signedCount Q') := majority_eq_signClass Q'
  exact nonempty_isometryEquiv_of_signClass_eq Q Q' hQ hQ' hcard (h1.symm.trans (h.trans h2))

/-- The classification of the quadratic forms over `ZMod 2` on finite spaces: two of them are
isometric exactly when the spaces have the same dimension, the radicals of the polar forms have
the same dimension, and the Arf invariants agree. -/
theorem nonempty_isometryEquiv_iff {W : Type*} [AddCommGroup W] [Module (ZMod 2) W] [Fintype W]
    (Q : QuadraticForm (ZMod 2) V) (Q' : QuadraticForm (ZMod 2) W) :
    Nonempty (QuadraticMap.IsometryEquiv Q Q') ↔
      Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) W ∧
      Module.finrank (ZMod 2) (LinearMap.ker Q.polarBilin) =
        Module.finrank (ZMod 2) (LinearMap.ker Q'.polarBilin) ∧
      arfInvariant Q = arfInvariant Q' := by
  classical
  constructor
  · rintro ⟨e⟩
    refine ⟨e.toLinearEquiv.finrank_eq, ?_, arfInvariant_isometryEquiv e⟩
    have hpolar : ∀ v v' : V, QuadraticMap.polar Q' (e.toLinearEquiv v) (e.toLinearEquiv v') =
        QuadraticMap.polar Q v v' := fun v v' => by
      show QuadraticMap.polar Q' (e v) (e v') = _
      simp only [QuadraticMap.polar, ← map_add, QuadraticMap.IsometryEquiv.map_app]
    have hmap : (LinearMap.ker Q.polarBilin).map (e.toLinearEquiv : V →ₗ[ZMod 2] W) =
        LinearMap.ker Q'.polarBilin := by
      ext w
      obtain ⟨v, rfl⟩ := e.toLinearEquiv.surjective w
      constructor
      · rintro ⟨v₀, hv₀, hv₀'⟩
        have hvv : v₀ = v := e.toLinearEquiv.injective hv₀'
        subst hvv
        rw [SetLike.mem_coe, LinearMap.mem_ker] at hv₀
        rw [LinearMap.mem_ker]
        ext w'
        obtain ⟨v', rfl⟩ := e.toLinearEquiv.surjective w'
        rw [QuadraticMap.polarBilin_apply_apply, hpolar, ← QuadraticMap.polarBilin_apply_apply,
          hv₀, LinearMap.zero_apply, LinearMap.zero_apply]
      · intro hw
        rw [LinearMap.mem_ker] at hw
        refine ⟨v, ?_, rfl⟩
        rw [SetLike.mem_coe, LinearMap.mem_ker]
        ext v'
        rw [QuadraticMap.polarBilin_apply_apply, ← hpolar, ← QuadraticMap.polarBilin_apply_apply,
          hw, LinearMap.zero_apply, LinearMap.zero_apply]
    rw [← hmap]
    exact (Submodule.equivMapOfInjective _ e.toLinearEquiv.injective _).finrank_eq
  · rintro ⟨hdim, hrad, harf⟩
    have hcard : Fintype.card V = Fintype.card W := by
      rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := V),
        Module.card_eq_pow_finrank (K := ZMod 2) (V := W), hdim]
    have hker : Nat.card (LinearMap.ker Q.polarBilin) =
        Nat.card (LinearMap.ker Q'.polarBilin) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Q.polarBilin),
        Module.card_eq_pow_finrank (K := ZMod 2) (V := LinearMap.ker Q'.polarBilin), hrad]
    have h1 : arfInvariant Q = signClass (signedCount Q) := majority_eq_signClass Q
    have h2 : arfInvariant Q' = signClass (signedCount Q') := majority_eq_signClass Q'
    exact nonempty_isometryEquiv_of_card_ker_eq_of_signClass_eq Q Q' hcard hker
      (h1.symm.trans (harf.trans h2))

/-- The hyperbolic plane and the anisotropic plane have nondegenerate polar forms and four
vectors each, but are not isometric: their Arf invariants differ. -/
theorem not_nonempty_isometryEquiv_planes :
    ¬ Nonempty (QuadraticMap.IsometryEquiv
      (Matrix.toQuadraticForm' (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) (ZMod 2)))
      (Matrix.toQuadraticForm' (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) (ZMod 2)))) := by
  rintro ⟨e⟩
  have h := arfInvariant_isometryEquiv e
  rw [arfInvariant_hyperbolicPlane, arfInvariant_anisotropicPlane] at h
  exact absurd h (by decide)

end ArfSanity

end QuadraticForm
