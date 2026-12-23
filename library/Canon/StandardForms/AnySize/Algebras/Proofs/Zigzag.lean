import Canon.StandardForms.AnySize.Algebras.Proofs.Chain

/-!
# Zigzags in a chain of four bimodules

A chain on the vertices `0, …, 4` whose first two steps and last two steps are isomorphic reads as
two bimodules `r = (0,1)`, `l = (1,2)` and their copies `(2,3)`, `(3,4)`.  A counit on `(0,2)` and
finitely many pairs of elements of `(1,2)` and `(2,3)` that satisfy the two zigzag equations give
the data of an adjunction of `l` and `r`: the unit sends `a` to `a · ∑ xᵢ yᵢ`, which commutes with
the algebra.

## Main definitions and results

* `StandardForms.AnySize.Algebras.Chain.Zigzag`: the data.
* `StandardForms.AnySize.Algebras.Chain.Zigzag.element_comm`: the element commutes with the algebra.
* `StandardForms.AnySize.Algebras.Chain.PairingData.zigzag`: two glued copies of a pairing give one.
-/

universe u

open CategoryTheory Simplicial

noncomputable section

namespace StandardForms.AnySize.Algebras

variable {k : Type u} [Field k]

namespace Chain

/-- The triangle on three vertices `a ≤ b ≤ c` of a simplex, as a monotone map. -/
abbrev triangleMap {n : ℕ} (a b c : Fin (n + 1)) (h : a ≤ b) (h' : b ≤ c) :
    Fin 3 →o Fin (n + 1) :=
  (SimplexCategory.mkOfLeComp a b c h h').toOrderHom

/-- The first two steps of a chain on five vertices. -/
abbrev firstSteps (ω : Chain k 4) : Chain k 2 :=
  (Chain.restrict (triangleMap 0 1 2 (by decide) (by decide))).obj ω

/-- The last two steps of a chain on five vertices. -/
abbrev lastSteps (ω : Chain k 4) : Chain k 2 :=
  (Chain.restrict (triangleMap 2 3 4 (by decide) (by decide))).obj ω

section Shift

variable {ω : Chain k 4} (e : firstSteps ω ≅ lastSteps ω)

/-- An identification of the two halves on the algebra at `0`. -/
def shiftStart : ω.car 0 0 le_rfl →ₗ[k] ω.car 2 2 le_rfl :=
  e.hom.app (le_refl (0 : Fin 3))

/-- An identification of the two halves on the algebra at `1`. -/
def shiftMiddle : ω.car 1 1 le_rfl →ₗ[k] ω.car 3 3 le_rfl :=
  e.hom.app (le_refl (1 : Fin 3))

/-- An identification of the two halves on the first step. -/
def shiftFirst : ω.car 0 1 (by decide) →ₗ[k] ω.car 2 3 (by decide) :=
  e.hom.app (show (0 : Fin 3) ≤ 1 by decide)

/-- The inverse identification on the first step. -/
def unshiftFirst : ω.car 2 3 (by decide) →ₗ[k] ω.car 0 1 (by decide) :=
  e.inv.app (show (0 : Fin 3) ≤ 1 by decide)

/-- The two identifications of the first step are inverse. -/
theorem shiftFirst_unshiftFirst (y : ω.car 2 3 (by decide)) :
    shiftFirst e (unshiftFirst e y) = y :=
  congrArg (fun f => Hom.app f (show (0 : Fin 3) ≤ 1 by decide) y) e.inv_hom_id

/-- The identification of the first step respects the right action. -/
theorem shiftFirst_comp (m : ω.car 0 1 (by decide)) (a : ω.car 1 1 le_rfl) :
    shiftFirst e (ω.comp (by decide) le_rfl m a) =
      ω.comp (by decide) le_rfl (shiftFirst e m) (shiftMiddle e a) :=
  e.hom.map_comp (show (0 : Fin 3) ≤ 1 by decide) le_rfl m a

end Shift

/-- The data of a zigzag in a chain on five vertices: an isomorphism of the first two steps with
the last two, a map of bimodules from `(0,2)` to the algebra at `2`, and pairs of elements of
`(1,2)` and `(2,3)` recovering every element of `(1,2)` and of `(0,1)`. -/
structure Zigzag (ω : Chain k 4) where
  /-- The identification of the two copies. -/
  shift : firstSteps ω ≅ lastSteps ω
  /-- The counit. -/
  counit : ω.car 0 2 (by decide) →ₗ[k] ω.car 2 2 le_rfl
  /-- The counit respects the left action, up to the identification. -/
  counit_left : ∀ (a : ω.car 0 0 le_rfl) (z : ω.car 0 2 (by decide)),
    counit (ω.comp le_rfl (by decide) a z) =
      ω.comp le_rfl le_rfl (shiftStart shift a) (counit z)
  /-- The counit respects the right action. -/
  counit_right : ∀ (z : ω.car 0 2 (by decide)) (b : ω.car 2 2 le_rfl),
    counit (ω.comp (by decide) le_rfl z b) = ω.comp le_rfl le_rfl (counit z) b
  /-- The number of pairs. -/
  r : ℕ
  /-- Elements of `(1,2)`. -/
  x : Fin r → ω.car 1 2 (by decide)
  /-- Elements of `(2,3)`. -/
  y : Fin r → ω.car 2 3 (by decide)
  /-- The zigzag equation on `(1,2)`. -/
  sum_left : ∀ m : ω.car 1 2 (by decide),
    ∑ i, ω.comp (by decide) le_rfl (x i)
      (counit (ω.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide)
        (unshiftFirst shift (y i)) m)) = m
  /-- The zigzag equation on `(0,1)`. -/
  sum_right : ∀ m : ω.car 0 1 (by decide),
    ∑ i, ω.comp le_rfl (by decide)
      (counit (ω.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide) m (x i))) (y i) =
        shiftFirst shift m

namespace Zigzag

variable {ω : Chain k 4} (Z : Zigzag ω)

/-- The element `∑ xᵢ yᵢ` of `(1,3)`. -/
def element : ω.car 1 3 (by decide) :=
  ∑ i, ω.comp (by decide) (by decide) (Z.x i) (Z.y i)

/-- The element commutes with the algebra, up to the identification. -/
theorem element_comm (a : ω.car 1 1 le_rfl) :
    ω.comp le_rfl (by decide) a Z.element =
      ω.comp (by decide) le_rfl Z.element (shiftMiddle Z.shift a) := by
  have h₂ : ∀ j, ∑ i, ω.comp le_rfl (show (2 : Fin 5) ≤ 3 by decide)
      (Z.counit (ω.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide)
        (ω.comp (i := 0) (j := 1) (l := 1) (by decide) le_rfl
          (unshiftFirst Z.shift (Z.y j)) a) (Z.x i))) (Z.y i) =
      ω.comp (by decide) le_rfl (Z.y j) (shiftMiddle Z.shift a) := fun j => by
    rw [Z.sum_right, shiftFirst_comp, shiftFirst_unshiftFirst]
  have h₁ : ∀ i, ω.comp le_rfl (show (1 : Fin 5) ≤ 2 by decide) a (Z.x i) =
      ∑ j, ω.comp (show (1 : Fin 5) ≤ 2 by decide) le_rfl (Z.x j)
        (Z.counit (ω.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide)
          (ω.comp (i := 0) (j := 1) (l := 1) (by decide) le_rfl
            (unshiftFirst Z.shift (Z.y j)) a) (Z.x i))) := fun i => by
    conv_lhs => rw [← Z.sum_left (ω.comp le_rfl (by decide) a (Z.x i))]
    exact Finset.sum_congr rfl fun j _ => by rw [ω.assoc]
  rw [element, map_sum, map_sum, LinearMap.sum_apply]
  calc ∑ i, ω.comp le_rfl _ a (ω.comp _ _ (Z.x i) (Z.y i))
      = ∑ i, ω.comp (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide)
          (ω.comp le_rfl _ a (Z.x i)) (Z.y i) :=
        Finset.sum_congr rfl fun i _ => (ω.assoc _ _ _ _ _ _).symm
    _ = ∑ i, ∑ j, ω.comp (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide) (Z.x j)
          (ω.comp le_rfl (show (2 : Fin 5) ≤ 3 by decide)
            (Z.counit (ω.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide)
              (ω.comp (i := 0) (j := 1) (l := 1) (by decide) le_rfl
                (unshiftFirst Z.shift (Z.y j)) a) (Z.x i))) (Z.y i)) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h₁, map_sum, LinearMap.sum_apply]
        exact Finset.sum_congr rfl fun j _ => ω.assoc _ _ _ _ _ _
    _ = ∑ j, ω.comp (show (1 : Fin 5) ≤ 2 by decide) (show (2 : Fin 5) ≤ 3 by decide) (Z.x j)
          (ω.comp (show (2 : Fin 5) ≤ 3 by decide) le_rfl (Z.y j) (shiftMiddle Z.shift a)) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => by rw [← map_sum, h₂]
    _ = _ := Finset.sum_congr rfl fun j _ => (ω.assoc _ _ _ _ _ _).symm

end Zigzag

/-- A pairing in a chain on three vertices with an identification of the algebra at the last one
with that at the first: a map of bimodules from the long carrier to the last algebra and finitely
many elements of the two steps that recover every element of either step. -/
structure PairingData (t : Chain k 2) (φ : t.car 2 2 le_rfl ≃ₗ[k] t.car 0 0 le_rfl) where
  /-- The pairing. -/
  pair : t.car 0 2 (by decide) →ₗ[k] t.car 2 2 le_rfl
  /-- The pairing respects the left action, up to the identification. -/
  pair_left : ∀ (a : t.car 0 0 le_rfl) z,
    pair (t.comp le_rfl (by decide) a z) = t.comp le_rfl le_rfl (φ.symm a) (pair z)
  /-- The pairing respects the right action. -/
  pair_right : ∀ z (b : t.car 2 2 le_rfl),
    pair (t.comp (by decide) le_rfl z b) = t.comp le_rfl le_rfl (pair z) b
  /-- The number of elements. -/
  r : ℕ
  /-- Elements of the second step. -/
  x : Fin r → t.car 1 2 (by decide)
  /-- Elements of the first step. -/
  y : Fin r → t.car 0 1 (by decide)
  /-- The zigzag equation on the second step. -/
  sum_second : ∀ m : t.car 1 2 (by decide), ∑ i, t.comp (by decide) le_rfl (x i)
    (pair (t.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide) (y i) m)) = m
  /-- The zigzag equation on the first step. -/
  sum_first : ∀ m : t.car 0 1 (by decide), ∑ i, t.comp le_rfl (by decide)
    (φ (pair (t.comp (i := 0) (j := 1) (l := 2) (by decide) (by decide) m (x i)))) (y i) = m

section Glue

variable {t : Chain k 2}

/-- A component of an isomorphism onto the pairing chain. -/
abbrev glueMap {D : Chain k 2} (e : D ≅ t) {i j : Fin 3} (h : i ≤ j) :
    D.car i j h →ₗ[k] t.car i j h :=
  e.hom.app h

/-- A component of the inverse of an isomorphism onto the pairing chain. -/
abbrev glueInv {D : Chain k 2} (e : D ≅ t) {i j : Fin 3} (h : i ≤ j) :
    t.car i j h →ₗ[k] D.car i j h :=
  e.inv.app h

/-- The components of an isomorphism of chains are inverse to each other. -/
theorem glueMap_glueInv {D : Chain k 2} (e : D ≅ t) {i j : Fin 3} (h : i ≤ j) (x) :
    glueMap e h (glueInv e h x) = x :=
  congrArg (fun f => Hom.app f h x) e.inv_hom_id

/-- The components of an isomorphism of chains are inverse to each other. -/
theorem glueInv_glueMap {D : Chain k 2} (e : D ≅ t) {i j : Fin 3} (h : i ≤ j) (x) :
    glueInv e h (glueMap e h x) = x :=
  congrArg (fun f => Hom.app f h x) e.hom_inv_id

variable {φ : t.car 2 2 le_rfl ≃ₗ[k] t.car 0 0 le_rfl} {ω : Chain k 4}

/-- Two copies of a pairing glued at the identified vertex form a zigzag. -/
def PairingData.zigzag (P : PairingData t φ) (e₁ : firstSteps ω ≅ t) (e₂ : lastSteps ω ≅ t)
    (hj : ∀ a : ω.car 2 2 le_rfl,
      glueMap e₂ (le_refl (0 : Fin 3)) a = φ (glueMap e₁ (le_refl (2 : Fin 3)) a)) :
    Zigzag ω where
  shift := e₁ ≪≫ e₂.symm
  counit := glueInv e₁ (le_refl (2 : Fin 3)) ∘ₗ P.pair ∘ₗ
    glueMap e₁ (show (0 : Fin 3) ≤ 2 by decide)
  counit_left a z := by
    have h₁ := e₁.hom.map_comp (le_refl (0 : Fin 3)) (show (0 : Fin 3) ≤ 2 by decide) a z
    have h₂ := e₁.inv.map_comp (le_refl (2 : Fin 3)) (le_refl (2 : Fin 3))
    have h₃ : ∀ b, glueInv e₁ (le_refl (2 : Fin 3)) (φ.symm b) =
        glueInv e₂ (le_refl (0 : Fin 3)) b := fun b => by
      refine (glueInv_glueMap e₂ (le_refl (0 : Fin 3)) _).symm.trans
        (congrArg (glueInv e₂ (le_refl (0 : Fin 3))) ?_)
      exact (hj _).trans ((congrArg φ (glueMap_glueInv e₁ (le_refl (2 : Fin 3)) _)).trans
        (φ.apply_symm_apply b))
    refine (congrArg (fun w => glueInv e₁ (le_refl (2 : Fin 3)) (P.pair w)) h₁).trans ?_
    refine (congrArg (glueInv e₁ (le_refl (2 : Fin 3))) (P.pair_left _ _)).trans ((h₂ _ _).trans ?_)
    exact congrArg (fun w => ω.comp le_rfl le_rfl w _) (h₃ _)
  counit_right z b := by
    have h₁ := e₁.hom.map_comp (show (0 : Fin 3) ≤ 2 by decide) le_rfl z b
    refine (congrArg (fun w => glueInv e₁ (le_refl (2 : Fin 3)) (P.pair w)) h₁).trans ?_
    refine (congrArg (glueInv e₁ (le_refl (2 : Fin 3))) (P.pair_right _ _)).trans
      ((e₁.inv.map_comp _ _ _ _).trans ?_)
    exact congrArg (fun w => ω.comp le_rfl le_rfl _ w) (glueInv_glueMap e₁ (le_refl (2 : Fin 3)) b)
  r := P.r
  x i := glueInv e₁ (show (1 : Fin 3) ≤ 2 by decide) (P.x i)
  y i := glueInv e₂ (show (0 : Fin 3) ≤ 1 by decide) (P.y i)
  sum_left m := by
    have hy : ∀ i, unshiftFirst (e₁ ≪≫ e₂.symm)
        (glueInv e₂ (show (0 : Fin 3) ≤ 1 by decide) (P.y i)) =
          glueInv e₁ (show (0 : Fin 3) ≤ 1 by decide) (P.y i) := fun i =>
      congrArg (glueInv e₁ _) (glueMap_glueInv e₂ _ _)
    have h := congrArg (glueInv e₁ (show (1 : Fin 3) ≤ 2 by decide))
      (P.sum_second (glueMap e₁ (show (1 : Fin 3) ≤ 2 by decide) m))
    replace h := ((map_sum _ _ _).symm.trans h).trans
      (glueInv_glueMap e₁ (show (1 : Fin 3) ≤ 2 by decide) m)
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    rw [hy]
    refine Eq.trans ?_
      (e₁.inv.map_comp (show (1 : Fin 3) ≤ 2 by decide) (le_refl (2 : Fin 3)) _ _).symm
    refine congrArg (fun w => ω.comp _ _ _ (glueInv e₁ (le_refl (2 : Fin 3)) (P.pair w))) ?_
    exact (e₁.hom.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) _
      m).trans
      (congrArg (fun w => t.comp _ _ w _) (glueMap_glueInv e₁ (show (0 : Fin 3) ≤ 1 by decide) _))
  sum_right m := by
    have h₂ : ∀ b, glueInv e₁ (le_refl (2 : Fin 3)) b =
        glueInv e₂ (le_refl (0 : Fin 3)) (φ b) := fun b => by
      refine (glueInv_glueMap e₂ (le_refl (0 : Fin 3)) _).symm.trans
        (congrArg (glueInv e₂ (le_refl (0 : Fin 3))) ?_)
      exact (hj _).trans (congrArg φ (glueMap_glueInv e₁ (le_refl (2 : Fin 3)) b))
    have h := congrArg (glueInv e₂ (show (0 : Fin 3) ≤ 1 by decide))
      (P.sum_first (glueMap e₁ (show (0 : Fin 3) ≤ 1 by decide) m))
    replace h := (map_sum _ _ _).symm.trans h
    refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) h
    refine Eq.trans ?_
      (e₂.inv.map_comp (le_refl (0 : Fin 3)) (show (0 : Fin 3) ≤ 1 by decide) _ _).symm
    refine congrArg (fun w => ω.comp le_rfl _ w _) ?_
    refine (congrArg (fun w => glueInv e₁ (le_refl (2 : Fin 3)) (P.pair w)) ?_).trans (h₂ _)
    exact (e₁.hom.map_comp (show (0 : Fin 3) ≤ 1 by decide) (show (1 : Fin 3) ≤ 2 by decide) m
      _).trans
      (congrArg (fun w => t.comp _ _ _ w) (glueMap_glueInv e₁ (show (1 : Fin 3) ≤ 2 by decide) _))

end Glue

end Chain

end StandardForms.AnySize.Algebras
