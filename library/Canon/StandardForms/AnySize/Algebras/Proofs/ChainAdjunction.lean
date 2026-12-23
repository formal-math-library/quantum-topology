import Canon.CobordismGeneral.Algebras.Proofs.AdjunctionCell
import Canon.StandardForms.AnySize.Algebras.Proofs.VertexLift

/-!
# Adjunctions of bimodules as adjunction cells of chains

An adjunction between two bimodules is given on a chain of four bimodules `r'`, `l`, `r`, `l'`
by an identification of the pair `r', l` with the pair `r, l'`, a central element of `l ⊗ r` and
a bimodule map out of `r' ⊗ l` with the two triangle identities.  The maps of chains of two
bimodules that whisker the unit and the counit are built from these.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Chain.homTwo`: a map of chains of two bimodules from its
  components.
* `StandardForms.AnySize.Algebras.Chain.Adjunction`: the data, in elements.
* `StandardForms.AnySize.Algebras.Chain.Adjunction.chainAdjunction`: the six maps of chains.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat

noncomputable section

namespace StandardForms.AnySize.Algebras

open CobordismGeneral.Algebras

variable {k : Type u} [Field k]

namespace Chain

/-- An element with the same vector as the source element is its image under an identification
of equal chains. -/
theorem eqToHom_app_eq {p : ℕ} {C D : Chain k p} (h : C = D) {i j : Fin (p + 1)} {hij : i ≤ j}
    (x : C.car i j hij) (y : D.car i j hij) (e : vec x = vec y) :
    Hom.app (eqToHom h) hij x = y :=
  vec_injective ((eqToHom_app_coe h hij x).trans e)

/-- A map of chains of one bimodule that keeps all vectors is an identification. -/
theorem eq_eqToHom_of_coe {C D : Chain k 1} (f : C ⟶ D) (h : C = D)
    (h₀ : ∀ x, vec (Hom.app f (le_refl 0) x) = vec x)
    (h₀₁ : ∀ x, vec (Hom.app f (Fin.zero_le 1) x) = vec x)
    (h₁ : ∀ x, vec (Hom.app f (le_refl 1) x) = vec x) : f = eqToHom h :=
  hom_ext fun i j hij x => vec_injective <| by
    refine Eq.trans ?_ (eqToHom_app_coe _ hij x).symm
    match i, j, hij with
    | 0, 0, _ => exact h₀ x
    | 0, 1, _ => exact h₀₁ x
    | 1, 1, _ => exact h₁ x

/-- The composite of two maps with an identification between them against a conjugate of a third,
on an element. -/
theorem conjugate_app {p : ℕ} {C₀ C₁ C₁' C₂ C₀' C₂' : Chain k p} (f : C₀ ⟶ C₁) (h₁ : C₁ = C₁')
    (g : C₁' ⟶ C₂) (h₀ : C₀ = C₀') (c : C₀' ⟶ C₂') (h₂ : C₂' = C₂) {i j : Fin (p + 1)}
    {hij : i ≤ j} (x : C₀.car i j hij) (y : C₁'.car i j hij) (z : C₀'.car i j hij)
    (hy : vec (Hom.app f hij x) = vec y) (hz : vec x = vec z)
    (e : vec (Hom.app g hij y) = vec (Hom.app c hij z)) :
    Hom.app (f ≫ eqToHom h₁ ≫ g) hij x = Hom.app (eqToHom h₀ ≫ c ≫ eqToHom h₂) hij x := by
  simp only [comp_app, LinearMap.comp_apply]
  rw [eqToHom_app_eq h₁ _ y hy, eqToHom_app_eq h₀ x z hz]
  exact (eqToHom_app_eq h₂ _ _ e.symm).symm

/-- The composite of three maps with identifications between them is an identification, on an
element that they move back to itself. -/
theorem triangle_app {p : ℕ} {C₀ C₁ C₁' C₂ C₂' C₃ : Chain k p} (f : C₀ ⟶ C₁) (h₁ : C₁ = C₁')
    (g : C₁' ⟶ C₂) (h₂ : C₂ = C₂') (l : C₂' ⟶ C₃) (h₀ : C₀ = C₃) {i j : Fin (p + 1)}
    {hij : i ≤ j} (x : C₀.car i j hij) (y : C₁'.car i j hij) (z : C₂'.car i j hij)
    (hy : vec (Hom.app f hij x) = vec y)
    (hz : vec (Hom.app g hij y) = vec z)
    (e : vec (Hom.app l hij z) = vec x) :
    Hom.app (f ≫ eqToHom h₁ ≫ g ≫ eqToHom h₂ ≫ l) hij x = Hom.app (eqToHom h₀) hij x := by
  simp only [comp_app, LinearMap.comp_apply]
  rw [eqToHom_app_eq h₁ _ y hy, eqToHom_app_eq h₂ _ z hz]
  exact (eqToHom_app_eq h₀ x _ e.symm).symm

section Two

variable {C D : Chain k 2}
  (a₀ : C.car 0 0 le_rfl →ₗ[k] D.car 0 0 le_rfl) (a₁ : C.car 1 1 le_rfl →ₗ[k] D.car 1 1 le_rfl)
  (a₂ : C.car 2 2 le_rfl →ₗ[k] D.car 2 2 le_rfl)
  (f₀₁ : C.car 0 1 (by decide) →ₗ[k] D.car 0 1 (by decide))
  (f₁₂ : C.car 1 2 (by decide) →ₗ[k] D.car 1 2 (by decide))
  (f₀₂ : C.car 0 2 (by decide) →ₗ[k] D.car 0 2 (by decide))

/-- A family of maps on all the carriers of a chain of two bimodules from the six maps. -/
def appTwo : ∀ {i j : Fin 3} (hij : i ≤ j), C.car i j hij →ₗ[k] D.car i j hij
  | 0, 0, _ => a₀
  | 1, 1, _ => a₁
  | 2, 2, _ => a₂
  | 0, 1, _ => f₀₁
  | 1, 2, _ => f₁₂
  | 0, 2, _ => f₀₂
  | 1, 0, h => absurd h (by decide)
  | 2, 0, h => absurd h (by decide)
  | 2, 1, h => absurd h (by decide)

/-- **A map of chains of two bimodules.** It is given by maps of the three algebras, by semilinear
maps of the two bimodules and by a map of the composite that sends composites to composites. -/
def homTwo (h₀ : a₀ (C.one 0) = D.one 0) (h₁ : a₁ (C.one 1) = D.one 1)
    (h₂ : a₂ (C.one 2) = D.one 2)
    (b₀ : Function.Bijective a₀) (b₁ : Function.Bijective a₁) (b₂ : Function.Bijective a₂)
    (m₀ : ∀ x y, a₀ (C.comp le_rfl le_rfl x y) = D.comp le_rfl le_rfl (a₀ x) (a₀ y))
    (m₁ : ∀ x y, a₁ (C.comp le_rfl le_rfl x y) = D.comp le_rfl le_rfl (a₁ x) (a₁ y))
    (m₂ : ∀ x y, a₂ (C.comp le_rfl le_rfl x y) = D.comp le_rfl le_rfl (a₂ x) (a₂ y))
    (l₀₁ : ∀ x y, f₀₁ (C.comp le_rfl _ x y) = D.comp le_rfl _ (a₀ x) (f₀₁ y))
    (r₀₁ : ∀ x y, f₀₁ (C.comp _ le_rfl x y) = D.comp _ le_rfl (f₀₁ x) (a₁ y))
    (l₁₂ : ∀ x y, f₁₂ (C.comp le_rfl _ x y) = D.comp le_rfl _ (a₁ x) (f₁₂ y))
    (r₁₂ : ∀ x y, f₁₂ (C.comp _ le_rfl x y) = D.comp _ le_rfl (f₁₂ x) (a₂ y))
    (c : ∀ x y, f₀₂ (C.comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) x y) =
      D.comp _ _ (f₀₁ x) (f₁₂ y)) : C ⟶ D := by
  let h01 : (0 : Fin 3) ≤ 1 := by decide
  let h12 : (1 : Fin 3) ≤ 2 := by decide
  have l₀₂ : ∀ x y, f₀₂ (C.comp le_rfl (h01.trans h12) x y) =
      D.comp le_rfl (h01.trans h12) (a₀ x) (f₀₂ y) := by
    intro x y
    induction y using (C.balanced h01 h12).induction_on with
    | zero => simp
    | tmul m n => rw [← C.assoc, c, c, l₀₁, D.assoc]
    | add p q hp hq => simp only [map_add, hp, hq]
  have r₀₂ : ∀ x y, f₀₂ (C.comp (h01.trans h12) le_rfl x y) =
      D.comp (h01.trans h12) le_rfl (f₀₂ x) (a₂ y) := by
    intro x y
    induction x using (C.balanced h01 h12).induction_on with
    | zero => simp
    | tmul m n => rw [C.assoc, c, c, r₁₂, ← D.assoc]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  refine
    { app := appTwo a₀ a₁ a₂ f₀₁ f₁₂ f₀₂
      map_one := fun i => match i with
        | 0 => h₀
        | 1 => h₁
        | 2 => h₂
      map_comp := fun {i j l} hij hjl => match i, j, l, hij, hjl with
        | 0, 0, 0, _, _ => m₀
        | 1, 1, 1, _, _ => m₁
        | 2, 2, 2, _, _ => m₂
        | 0, 0, 1, _, _ => l₀₁
        | 0, 1, 1, _, _ => r₀₁
        | 1, 1, 2, _, _ => l₁₂
        | 1, 2, 2, _, _ => r₁₂
        | 0, 0, 2, _, _ => l₀₂
        | 0, 2, 2, _, _ => r₀₂
        | 0, 1, 2, _, _ => c
        | 0, 1, 0, _, h => absurd h (by decide)
        | 0, 2, 0, _, h => absurd h (by decide)
        | 0, 2, 1, _, h => absurd h (by decide)
        | 1, 0, 0, h, _ => absurd h (by decide)
        | 1, 0, 1, h, _ => absurd h (by decide)
        | 1, 0, 2, h, _ => absurd h (by decide)
        | 1, 1, 0, _, h => absurd h (by decide)
        | 1, 2, 0, _, h => absurd h (by decide)
        | 1, 2, 1, _, h => absurd h (by decide)
        | 2, 0, 0, h, _ => absurd h (by decide)
        | 2, 0, 1, h, _ => absurd h (by decide)
        | 2, 0, 2, h, _ => absurd h (by decide)
        | 2, 1, 0, h, _ => absurd h (by decide)
        | 2, 1, 1, h, _ => absurd h (by decide)
        | 2, 1, 2, h, _ => absurd h (by decide)
        | 2, 2, 0, _, h => absurd h (by decide)
        | 2, 2, 1, _, h => absurd h (by decide)
      bijective := fun i => match i with
        | 0 => b₀
        | 1 => b₁
        | 2 => b₂ }

end Two

variable (W : Chain k 4)

/-- The triangle of a chain on three of its vertices. -/
abbrev tri (a b c : Fin 5) : Chain k 2 :=
  chainTriangle (chainFunctor k) W a b c

/-- An adjunction on a chain `r'`, `l`, `r`, `l'` of four bimodules, in elements: an isomorphism of
the first pair with the last, a central element of `l ⊗ r`, a bimodule map out of `r' ⊗ l` to the
algebra in the middle, and the two triangle identities, for the maps that the counit induces on
the composites by balancing. -/
structure Adjunction where
  /-- The identification of the pairs. -/
  T : tri W 0 1 2 ≅ tri W 2 3 4
  /-- The image of `1` under the unit. -/
  unit : W.car 1 3 (by decide)
  unit_comm : ∀ a : W.car 1 1 le_rfl, W.comp le_rfl (by decide) a unit =
    W.comp (show (1 : Fin 5) ≤ 3 by decide) (le_refl (3 : Fin 5)) unit
      (Hom.app T.hom (le_refl (1 : Fin 3)) a)
  /-- The counit. -/
  counit : W.car 0 2 (by decide) →ₗ[k] W.car 2 2 le_rfl
  counit_left : ∀ (a : W.car 0 0 le_rfl) y, counit (W.comp le_rfl (by decide) a y) =
    W.comp (le_refl (2 : Fin 5)) le_rfl (Hom.app T.hom (le_refl (0 : Fin 3)) a) (counit y)
  counit_right : ∀ y (b : W.car 2 2 le_rfl),
    counit (W.comp (by decide) le_rfl y b) = W.comp le_rfl le_rfl (counit y) b
  right_triangle : ∀ f : W.car 0 3 (by decide) →ₗ[k] W.car 2 3 (by decide),
    (∀ y z, f (W.comp (show (0 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide) y z) =
      W.comp le_rfl _ (counit y) z) →
    ∀ x : W.car 0 1 (by decide), f (W.comp _ _ x unit) =
      Hom.app T.hom (show (0 : Fin 3) ≤ 1 by decide) x
  left_triangle : ∀ f : W.car 1 4 (by decide) →ₗ[k] W.car 1 2 (by decide),
    (∀ y w, f (W.comp (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 4 by decide) y
      (Hom.app T.hom (show (0 : Fin 3) ≤ 2 by decide) w)) = W.comp _ le_rfl y (counit w)) →
    ∀ x : W.car 1 2 (by decide),
      f (W.comp (show (1 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide) unit
        (Hom.app T.hom (show (1 : Fin 3) ≤ 2 by decide) x)) = x

namespace Adjunction

variable {W} (d : Adjunction W)

/-- The inverse identification undoes the identification. -/
theorem inv_hom_apply {i j : Fin 3} (hij : i ≤ j) (x : (tri W 0 1 2).car i j hij) :
    Hom.app d.T.inv hij (Hom.app d.T.hom hij x) = x :=
  congrArg (fun f => Hom.app f hij x) d.T.hom_inv_id

/-- The identification undoes the inverse identification. -/
theorem hom_inv_apply {i j : Fin 3} (hij : i ≤ j) (x : (tri W 2 3 4).car i j hij) :
    Hom.app d.T.hom hij (Hom.app d.T.inv hij x) = x :=
  congrArg (fun f => Hom.app f hij x) d.T.inv_hom_id

/-- The identification on the algebra at the vertex `0`, with values in that at `2`. -/
def shiftZero : W.car 0 0 le_rfl →ₗ[k] W.car 2 2 le_rfl :=
  Hom.app d.T.hom (le_refl (0 : Fin 3))

/-- The identification on the algebra at the vertex `1`, with values in that at `3`. -/
def shiftOne : W.car 1 1 le_rfl →ₗ[k] W.car 3 3 le_rfl :=
  Hom.app d.T.hom (le_refl (1 : Fin 3))

/-- The inverse identification on the algebra at the vertex `3`. -/
def unshiftOne : W.car 3 3 le_rfl →ₗ[k] W.car 1 1 le_rfl :=
  Hom.app d.T.inv (le_refl (1 : Fin 3))

/-- The inverse identification on the algebra at the vertex `4`. -/
def unshiftTwo : W.car 4 4 le_rfl →ₗ[k] W.car 2 2 le_rfl :=
  Hom.app d.T.inv (le_refl (2 : Fin 3))

/-- The inverse identification on the composite of the last pair. -/
def unshiftPair : W.car 2 4 (by decide) →ₗ[k] W.car 0 2 (by decide) :=
  Hom.app d.T.inv (show (0 : Fin 3) ≤ 2 by decide)

/-- An element of the algebra at the vertex `3` passes the unit and becomes its image under the
inverse identification. -/
theorem unit_comm_unshift (x : W.car 3 3 le_rfl) :
    W.comp le_rfl (by decide) (d.unshiftOne x) d.unit =
      W.comp (show (1 : Fin 5) ≤ 3 by decide) le_rfl d.unit x :=
  (d.unit_comm _).trans (congrArg (W.comp _ _ d.unit) (d.hom_inv_apply (le_refl (1 : Fin 3)) x))

/-- The inverse identification of a product with an element of the algebra at the vertex `2`. -/
theorem counit_unshiftPair_left (x : W.car 2 2 le_rfl) (y : W.car 2 4 (by decide)) :
    d.counit (d.unshiftPair (W.comp le_rfl (by decide) x y)) =
      W.comp le_rfl le_rfl x (d.counit (d.unshiftPair y)) :=
  (congrArg d.counit (d.T.inv.map_comp (le_refl (0 : Fin 3))
    (show (0 : Fin 3) ≤ 2 by decide) x y)).trans ((d.counit_left _ _).trans
      (congrArg (fun t => W.comp le_rfl le_rfl t _) (d.hom_inv_apply (le_refl (0 : Fin 3)) x)))

/-- The inverse identification of a product with an element of the algebra at the vertex `4`. -/
theorem counit_unshiftPair_right (x : W.car 2 4 (by decide)) (y : W.car 4 4 le_rfl) :
    d.counit (d.unshiftPair (W.comp (by decide) le_rfl x y)) =
      W.comp le_rfl le_rfl (d.counit (d.unshiftPair x)) (d.unshiftTwo y) :=
  (congrArg d.counit (d.T.inv.map_comp (show (0 : Fin 3) ≤ 2 by decide)
    (le_refl (2 : Fin 3)) x y)).trans (d.counit_right _ _)

/-- The whiskered unit. -/
def whiskerC : tri W 0 1 1 ⟶ tri W 0 1 3 :=
  homTwo (C := tri W 0 1 1) (D := tri W 0 1 3)
    (LinearMap.id : W.car 0 0 le_rfl →ₗ[k] W.car 0 0 le_rfl)
    (LinearMap.id : W.car 1 1 le_rfl →ₗ[k] W.car 1 1 le_rfl)
    d.shiftOne
    (LinearMap.id : W.car 0 1 (by decide) →ₗ[k] W.car 0 1 (by decide))
    ((W.comp (le_refl (1 : Fin 5)) (show (1 : Fin 5) ≤ 3 by decide)).flip d.unit)
    ((W.comp (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 3 by decide)).flip d.unit)
    rfl rfl (d.T.hom.map_one 1) Function.bijective_id Function.bijective_id
    (d.T.hom.bijective 1) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y => d.T.hom.map_comp (le_refl (1 : Fin 3)) le_rfl x y)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y => W.assoc _ _ _ x y d.unit)
    (fun x y => (W.assoc _ _ _ x y d.unit).trans ((congrArg (W.comp le_rfl _ x)
      (d.unit_comm y)).trans (W.assoc _ _ _ x d.unit _).symm))
    (fun x y => W.assoc _ _ _ x y d.unit)

/-- The whiskered copy of the unit. -/
def whiskerA : tri W 3 3 4 ⟶ tri W 1 3 4 :=
  homTwo (C := tri W 3 3 4) (D := tri W 1 3 4)
    d.unshiftOne
    (LinearMap.id : W.car 3 3 le_rfl →ₗ[k] W.car 3 3 le_rfl)
    (LinearMap.id : W.car 4 4 le_rfl →ₗ[k] W.car 4 4 le_rfl)
    (W.comp (show (1 : Fin 5) ≤ 3 by decide) (le_refl (3 : Fin 5)) d.unit)
    (LinearMap.id : W.car 3 4 (by decide) →ₗ[k] W.car 3 4 (by decide))
    (W.comp (show (1 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide) d.unit)
    (d.T.inv.map_one 1) rfl rfl (d.T.inv.bijective 1) Function.bijective_id Function.bijective_id
    (fun x y => d.T.inv.map_comp (le_refl (1 : Fin 3)) le_rfl x y) (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun x y => (W.assoc _ _ _ d.unit x y).symm.trans
      ((congrArg (fun t => W.comp _ _ t y) (d.unit_comm_unshift x).symm).trans
        (W.assoc _ _ _ (d.unshiftOne x) d.unit y)))
    (fun x y => (W.assoc _ _ _ d.unit x y).symm)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y => (W.assoc _ _ _ d.unit x y).symm)

/-- The map that the counit induces on the composite with a bimodule after it. -/
def counitThree : W.car 0 3 (by decide) →ₗ[k] W.car 2 3 (by decide) :=
  (W.balanced (show (0 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)).lift
    (Z := W.car 2 3 (by decide))
    ((W.comp (le_refl (2 : Fin 5)) (show (2 : Fin 5) ≤ 3 by decide)) ∘ₗ d.counit)
    fun m a n => (congrArg (fun t => W.comp _ _ t n) (d.counit_right m a)).trans
      (W.assoc _ _ _ (d.counit m) a n)

/-- Its value on a composite. -/
theorem counitThree_comp (y : W.car 0 2 (by decide)) (z : W.car 2 3 (by decide)) :
    d.counitThree (W.comp (show (0 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide) y z) =
      W.comp le_rfl (show (2 : Fin 5) ≤ 3 by decide) (d.counit y) z :=
  IsBalanced.lift_apply _ _ _ y z

/-- The map that the copy of the counit induces on the composite with a bimodule before it. -/
def counitFour : W.car 1 4 (by decide) →ₗ[k] W.car 1 2 (by decide) :=
  (W.balanced (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 4 by decide)).lift
    (Z := W.car 1 2 (by decide))
    ((W.comp (show (1 : Fin 5) ≤ 2 by decide) (le_refl (2 : Fin 5))).compl₂
      (d.counit ∘ₗ d.unshiftPair))
    fun m a n => (W.assoc _ _ _ m a (d.counit (d.unshiftPair n))).trans
      (congrArg (W.comp _ _ m) (d.counit_unshiftPair_left a n).symm)

/-- Its value on a composite. -/
theorem counitFour_comp (y : W.car 1 2 (by decide)) (z : W.car 2 4 (by decide)) :
    d.counitFour (W.comp (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 4 by decide) y z) =
      W.comp (show (1 : Fin 5) ≤ 2 by decide) le_rfl y (d.counit (d.unshiftPair z)) :=
  IsBalanced.lift_apply _ _ _ y z

/-- The whiskered counit. -/
def whiskerD : tri W 0 2 3 ⟶ tri W 2 2 3 :=
  homTwo (C := tri W 0 2 3) (D := tri W 2 2 3)
    d.shiftZero
    (LinearMap.id : W.car 2 2 le_rfl →ₗ[k] W.car 2 2 le_rfl)
    (LinearMap.id : W.car 3 3 le_rfl →ₗ[k] W.car 3 3 le_rfl)
    d.counit
    (LinearMap.id : W.car 2 3 (by decide) →ₗ[k] W.car 2 3 (by decide))
    d.counitThree
    (d.T.hom.map_one 0) rfl rfl (d.T.hom.bijective 0) Function.bijective_id Function.bijective_id
    (fun x y => d.T.hom.map_comp (le_refl (0 : Fin 3)) le_rfl x y) (fun _ _ => rfl)
    (fun _ _ => rfl)
    (fun x y => d.counit_left x y) (fun x y => d.counit_right x y)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y => d.counitThree_comp x y)

/-- The whiskered copy of the counit. -/
def whiskerB : tri W 1 2 4 ⟶ tri W 1 2 2 :=
  homTwo (C := tri W 1 2 4) (D := tri W 1 2 2)
    (LinearMap.id : W.car 1 1 le_rfl →ₗ[k] W.car 1 1 le_rfl)
    (LinearMap.id : W.car 2 2 le_rfl →ₗ[k] W.car 2 2 le_rfl)
    d.unshiftTwo
    (LinearMap.id : W.car 1 2 (by decide) →ₗ[k] W.car 1 2 (by decide))
    (d.counit ∘ₗ d.unshiftPair)
    d.counitFour
    rfl rfl (d.T.inv.map_one 2) Function.bijective_id Function.bijective_id (d.T.inv.bijective 2)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y => d.T.inv.map_comp (le_refl (2 : Fin 3)) le_rfl x y)
    (fun _ _ => rfl) (fun _ _ => rfl)
    (fun x y => d.counit_unshiftPair_left x y)
    (fun x y => d.counit_unshiftPair_right x y)
    (fun x y => d.counitFour_comp x y)

/-- The six maps of chains of an adjunction in elements. -/
def chainAdjunction : ChainAdjunction (chainFunctor k) W where
  T := d.T
  A := d.whiskerA
  B := d.whiskerB
  C := d.whiskerC
  D := d.whiskerD
  face_A := eq_eqToHom_of_coe _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  face_B := eq_eqToHom_of_coe _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  face_C := eq_eqToHom_of_coe _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  face_D := eq_eqToHom_of_coe _ _ (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  unit_copy := hom_ext fun i j hij x => by
    match i, j, hij with
    | 0, 0, _ =>
      exact conjugate_app _ _ _ _ _ _ x (d.unshiftOne x) x rfl rfl rfl
    | 0, 1, _ =>
      exact conjugate_app _ _ _ _ _ _ x (d.unshiftOne x) x rfl rfl
          (congrArg vec (d.unit_comm_unshift x))
    | 1, 1, _ =>
      exact conjugate_app _ _ _ _ _ _ x (d.unshiftOne x) x rfl rfl
          (congrArg vec (d.hom_inv_apply (le_refl (1 : Fin 3)) x))
  counit_copy := hom_ext fun i j hij x => by
    match i, j, hij with
    | 0, 0, _ =>
      exact conjugate_app _ _ _ _ _ _ x
          (Hom.app d.T.inv (le_refl (0 : Fin 3)) x) x rfl rfl
          (congrArg vec (d.hom_inv_apply (le_refl (0 : Fin 3)) x))
    | 0, 1, _ =>
      exact conjugate_app _ _ _ _ _ _ x (d.unshiftPair x) x rfl rfl rfl
    | 1, 1, _ =>
      exact conjugate_app _ _ _ _ _ _ x (d.unshiftTwo x) x rfl rfl rfl
  left_triangle := hom_ext fun i j hij x => by
    match i, j, hij with
    | 0, 0, _ =>
      exact triangle_app _ _ _ _ _ _ x (d.shiftOne x) x rfl
          (congrArg vec (d.inv_hom_apply (le_refl (1 : Fin 3)) x)) rfl
    | 0, 1, _ =>
      exact triangle_app _ _ _ _ _ _ x
          (Hom.app d.T.hom (show (1 : Fin 3) ≤ 2 by decide) x)
          (W.comp (show (1 : Fin 5) ≤ 3 by decide) (show (3 : Fin 5) ≤ 4 by decide) d.unit
            (Hom.app d.T.hom (show (1 : Fin 3) ≤ 2 by decide) x)) rfl rfl
          (congrArg vec (d.left_triangle d.counitFour (fun y w =>
            (d.counitFour_comp y _).trans (congrArg (fun t => W.comp _ _ y (d.counit t))
              (d.inv_hom_apply (show (0 : Fin 3) ≤ 2 by decide) w))) x))
    | 1, 1, _ =>
      exact triangle_app _ _ _ _ _ _ x
          (Hom.app d.T.hom (le_refl (2 : Fin 3)) x) (Hom.app d.T.hom (le_refl (2 : Fin 3)) x)
          rfl rfl
          (congrArg vec (d.inv_hom_apply (le_refl (2 : Fin 3)) x))
  right_triangle := hom_ext fun i j hij x => by
    match i, j, hij with
    | 0, 0, _ =>
      exact triangle_app _ _ _ _ _ _ x x (d.shiftZero x) rfl rfl
          (congrArg vec (d.inv_hom_apply (le_refl (0 : Fin 3)) x))
    | 0, 1, _ =>
      exact triangle_app _ _ _ _ _ _ x
          (W.comp (show (0 : Fin 5) ≤ 1 by decide) (show (1 : Fin 5) ≤ 3 by decide) x d.unit)
          (Hom.app d.T.hom (show (0 : Fin 3) ≤ 1 by decide) x) rfl
          (congrArg vec (d.right_triangle d.counitThree d.counitThree_comp x))
          (congrArg vec (d.inv_hom_apply (show (0 : Fin 3) ≤ 1 by decide) x))
    | 1, 1, _ =>
      exact triangle_app _ _ _ _ _ _ x (d.shiftOne x) (d.shiftOne x) rfl rfl
          (congrArg vec (d.inv_hom_apply (le_refl (1 : Fin 3)) x))

/-- An adjunction in elements gives an adjoint pair in the levelwise classification diagram of
the chains, on bimodules isomorphic to the middle ones. -/
theorem isAdjointPair (d : Adjunction W) {l r : (chainFunctor k).obj (op ⦋1⦌)}
    (el : l ≅ chainEdge (chainFunctor k) W 1 2) (er : r ≅ chainEdge (chainFunctor k) W 2 3) :
    AdmitsAdjoints.IsAdjointPair (levelNerves (chainFunctor k)) (isoNervePoint l)
      (isoNervePoint r) :=
  d.chainAdjunction.isAdjointPair el er

end Adjunction

end Chain

end StandardForms.AnySize.Algebras
