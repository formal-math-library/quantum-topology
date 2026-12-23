import Canon.AlgebraicGeometry.DModule.Crystal.IndFinite.Sanity
import Canon.Lemmas.ComplementaryLemmas.TwistedCrystal.StructureTwist
import Canon.RepresentationTheory.GeometricLanglands.Oper.Algebroid.TwistedModule
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Tests for twisted D-crystals

* On the diagonal `τ` is given by `β`: for the trivial twist it is the identity.
* On a point the twisted modules for the trivial twist are the vector spaces, with all linear maps.
* For the trivial twist vector fields act on `M` from the right, and morphisms commute with them.
  On the affine line this gives the relation of the Weyl algebra.
* The pullback to `V` of a vector space is a twisted module for the trivial twist. On the formal
  line these are the delta functions at the origin.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Simplicial ChangeOfRings CosimplicialObject
open TwistedDescentData

namespace ComplementaryLemmas.TwistedCrystalTests

section Diagonal

variable (T : TwistedDescentData.{u})

/-- The restriction of functions on `V⟨n + 1⟩` to the diagonal. -/
abbrev restrict (n : SimplexCategory) : T.ring.obj n →+* T.ring.obj ⦋0⦌ :=
  (T.ring.map (SimplexCategory.const n ⦋0⦌ 0)).hom

theorem restrict_map {m n : SimplexCategory} (f : m ⟶ n) (a : T.ring.obj m) :
    restrict T n ((T.ring.map f).hom a) = restrict T m a :=
  (congr($(T.ring.map_comp f (SimplexCategory.const n ⦋0⦌ 0)) a)).symm

theorem restrict_zero (a : T.ring.obj ⦋0⦌) : restrict T ⦋0⦌ a = a := by
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by decide
  exact congr($((congrArg T.ring.map h).trans (T.ring.map_id ⦋0⦌)) a)

variable {T} (M : T.TwistedModule)

/-- The section of `p^! M` supported on the diagonal that is given by an element of `M`. -/
def diagonal {n : SimplexCategory} (f : ⦋0⦌ ⟶ n) (m : M.obj) : (T.pullback f).obj M.obj :=
  formalShriek.mk
    { toFun := fun b => restrict T n b • m
      map_zero' := by rw [map_zero, zero_smul]
      map_add' := fun b b' => by rw [map_add, add_smul] }
    (fun a b => by
      change restrict T n ((T.ring.map f).hom a * b) • m = a • restrict T n b • m
      rw [map_mul, restrict_map, restrict_zero, mul_smul])
    ((M.discrete m).imp fun k hk b hb => hk _ (by
      have h := Ideal.mem_map_of_mem (restrict T n) hb
      rw [Ideal.map_pow] at h
      exact Ideal.pow_right_mono Ideal.map_comap_le k h))

theorem slice_diagonal {n : SimplexCategory} (f : ⦋0⦌ ⟶ ⦋1⦌) (g : ⦋1⦌ ⟶ n) {h : ⦋0⦌ ⟶ n} (w w')
    (m : M.obj) (c : T.ring.obj n) :
    formalShriek.slice (f := T.ring.map f) (J := T.diagonalIdeal ⦋1⦌) (g := T.ring.map g)
      (h := T.ring.map h) w w' (diagonal M h m) c = diagonal M f (restrict T n c • m) :=
  formalShriek.ext fun b => by
    change restrict T n ((T.ring.map g).hom b * c) • m = restrict T ⦋1⦌ b • restrict T n c • m
    rw [map_mul, restrict_map, mul_smul]

/-- The restriction to the diagonal of `τ(- ⊗ r)`, as a map from `M` to `M`. -/
def tauDiagonal (r : T.twist.R) (m : M.obj) : M.obj :=
  formalShriek.eval (M.τ.hom (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r)) 1

theorem tauDiagonal_smul (r : T.twist.R) (a : T.ring.obj ⦋0⦌) (m : M.obj) :
    tauDiagonal M r (a • m) = a • tauDiagonal M r m := by
  let s := (T.ring.map (SimplexCategory.δ (n := 0) 0)).hom a
  have h : diagonal M (SimplexCategory.δ 1) (a • m) = s • diagonal M (SimplexCategory.δ 1) m :=
    formalShriek.ext fun b => by
      change restrict T ⦋1⦌ b • a • m = restrict T ⦋1⦌ (b * s) • m
      rw [map_mul, restrict_map, restrict_zero, mul_smul]
  have h' : M.τ.hom (diagonal M (SimplexCategory.δ 1) (a • m) ⊗ₜ r) =
      s • M.τ.hom (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r) := by
    rw [h]
    exact map_smul M.τ.hom.hom s (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r)
  calc tauDiagonal M r (a • m)
    _ = formalShriek.eval (M.τ.hom (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r)) (s * 1) := by
      rw [tauDiagonal, h', mul_comm]; rfl
    _ = a • tauDiagonal M r m := formalShriek.eval_mul _ a 1

theorem faceTwist_diagonal (r : T.twist.R) {n : SimplexCategory} (p : ⦋1⦌ ⟶ n) {a b : ⦋0⦌ ⟶ n}
    (ha : SimplexCategory.δ 1 ≫ p = a) (hb : SimplexCategory.δ 0 ≫ p = b) (m : M.obj) :
    T.faceTwist M.τ.hom p ha hb (diagonal M a m ⊗ₜ pureTensor p 1 r) =
      diagonal M b (tauDiagonal M r m) :=
  formalShriek.ext fun x => by
    have h : formalShriek.eval (T.faceTwist M.τ.hom p ha hb
        (diagonal M a m ⊗ₜ pureTensor p 1 r)) x =
        formalShriek.eval (M.τ.hom (formalShriek.slice (f := T.ring.map (SimplexCategory.δ 1))
          (J := T.diagonalIdeal ⦋1⦌) (g := T.ring.map p)
          (by rw [← ha]; exact (T.ring.map_comp _ p).symm) (T.diagonalIdeal_le_comap p)
          (diagonal M a m) (x * 1) ⊗ₜ r)) 1 := rfl
    rw [h, slice_diagonal, mul_one]
    exact tauDiagonal_smul M r _ m

theorem tmul_injective {R : Type u} [CommRing R] {X N : Type u} [AddCommGroup X] [Module R X]
    [AddCommGroup N] [Module R N] {r : N} (hr : Function.Bijective fun a : R => a • r) :
    Function.Injective fun x : X => x ⊗ₜ[R] r := by
  let e : R ≃ₗ[R] N := LinearEquiv.ofBijective (LinearMap.toSpanSingleton R N r) hr
  have he : e.symm r = 1 := e.symm_apply_eq.2 (one_smul R r).symm
  refine Function.LeftInverse.injective (g := (TensorProduct.rid R X) ∘ (e.symm.lTensor X))
    fun x => ?_
  rw [Function.comp_apply, LinearEquiv.lTensor_tmul, he, TensorProduct.rid_tmul, one_smul]

theorem tau_diagonal (r : T.twist.R) (m : M.obj) :
    M.τ.hom (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r) =
      diagonal M (SimplexCategory.δ 0) (tauDiagonal M r m) := formalShriek.ext fun b => by
  have h1 : b • diagonal M (SimplexCategory.δ 1) m =
      diagonal M (SimplexCategory.δ 1) (restrict T ⦋1⦌ b • m) :=
    formalShriek.ext fun b' => by
      change restrict T ⦋1⦌ (b' * b) • m = restrict T ⦋1⦌ b' • restrict T ⦋1⦌ b • m
      rw [map_mul, mul_smul]
  have h2 : M.τ.hom ((b • diagonal M (SimplexCategory.δ 1) m) ⊗ₜ r) =
      b • M.τ.hom (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r) :=
    map_smul M.τ.hom.hom b (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r)
  have h3 := tauDiagonal_smul M r (restrict T ⦋1⦌ b) m
  rw [tauDiagonal, ← h1, h2, formalShriek.eval_smul, one_mul] at h3
  exact h3

theorem tauDiagonal_injective {r : T.twist.R}
    (hr : Function.Bijective fun a : T.ring.obj ⦋1⦌ => a • r) :
    Function.Injective (tauDiagonal M r) := fun m m' h => by
  have h3 : M.τ.hom (diagonal M (SimplexCategory.δ 1) m ⊗ₜ r) =
      M.τ.hom (diagonal M (SimplexCategory.δ 1) m' ⊗ₜ r) :=
    by rw [tau_diagonal, tau_diagonal, h]
  have h4 := tmul_injective hr (M.τ.toLinearEquiv.injective h3)
  have h5 := congrArg (formalShriek.eval · 1) h4
  change restrict T ⦋1⦌ 1 • m = restrict T ⦋1⦌ 1 • m' at h5
  rwa [map_one, one_smul, one_smul] at h5

/-- Let `r` trivialise `R`, with `β(r ⊗ r) = c r`. On the diagonal `τ` is then multiplication by
`c`. -/
theorem tauDiagonal_eq {r : T.twist.R}
    (hr : Function.Bijective fun a : T.ring.obj ⦋1⦌ => a • r) {c : T.ring.obj ⦋2⦌}
    (hc : T.twist.β.hom (pureTensor (SimplexCategory.δ 2) 1 r ⊗ₜ
      pureTensor (SimplexCategory.δ 0) 1 r) = c • pureTensor (SimplexCategory.δ 1) 1 r)
    (m : M.obj) : tauDiagonal M r m = restrict T ⦋2⦌ c • m := by
  apply tauDiagonal_injective M hr
  let v (i : Fin 3) : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ i
  let F := T.faceTwist M.τ.hom (SimplexCategory.δ (n := 1) 1) (a := v 0) (b := v 2) (by decide)
    (by decide)
  have h : T.faceTwist M.τ.hom (SimplexCategory.δ 0) (a := v 1) (b := v 2) (by decide) (by decide)
        (T.faceTwist M.τ.hom (SimplexCategory.δ 2) (a := v 0) (b := v 1) (by decide) (by decide)
          (diagonal M (v 0) m ⊗ₜ pureTensor (SimplexCategory.δ 2) 1 r) ⊗ₜ
            pureTensor (SimplexCategory.δ 0) 1 r) =
      F (diagonal M (v 0) m ⊗ₜ T.twist.β.hom (pureTensor (SimplexCategory.δ 2) 1 r ⊗ₜ
          pureTensor (SimplexCategory.δ 0) 1 r)) :=
    congr($(M.cocycle) (diagonal M (v 0) m ⊗ₜ pureTensor (SimplexCategory.δ 2) 1 r ⊗ₜ
      pureTensor (SimplexCategory.δ 0) 1 r))
  have h' : F (diagonal M (v 0) m ⊗ₜ[T.ring.obj ⦋2⦌] (c • pureTensor (SimplexCategory.δ 1) 1 r)) =
      c • diagonal M (v 2) (tauDiagonal M r m) := by
    rw [← faceTwist_diagonal M r (SimplexCategory.δ 1) (a := v 0) (by decide) (by decide),
      TensorProduct.tmul_smul]
    exact map_smul F.hom c _
  rw [hc, h', faceTwist_diagonal, faceTwist_diagonal] at h
  have h2 := congrArg (formalShriek.eval · 1) h
  change restrict T ⦋2⦌ 1 • tauDiagonal M r (tauDiagonal M r m) =
    restrict T ⦋2⦌ (1 * c) • tauDiagonal M r m at h2
  rwa [map_one, one_smul, one_mul, ← tauDiagonal_smul] at h2

end Diagonal

section Leibniz

variable {T : TwistedDescentData.{u}} (M : T.TwistedModule)

/-- The section of `p₁^! M` given by an element of `M` and a vector field along the diagonal. -/
def normal (D : T.ring.obj ⦋1⦌ →+ T.ring.obj ⦋0⦌)
    (hD : ∀ b b', D (b * b') = restrict T ⦋1⦌ b * D b' + restrict T ⦋1⦌ b' * D b)
    (hD' : ∀ a, D ((T.ring.map (SimplexCategory.δ (n := 0) 1)).hom a) = 0) (m : M.obj) :
    (T.pullback (SimplexCategory.δ (n := 0) 1)).obj M.obj :=
  formalShriek.mk
    { toFun := fun b => D b • m
      map_zero' := by rw [map_zero, zero_smul]
      map_add' := fun b b' => by rw [map_add, add_smul] }
    (fun a b => by
      change D ((T.ring.map _).hom a * b) • m = a • D b • m
      rw [hD, hD', restrict_map, restrict_zero, mul_zero, add_zero, mul_smul])
    (by
      obtain ⟨k, hk⟩ := M.discrete m
      refine ⟨k + 1, fun b hb => hk _ ?_⟩
      clear hk
      induction k generalizing b with
      | zero => rw [pow_zero, Ideal.one_eq_top]; trivial
      | succ k ih =>
        rw [pow_succ] at hb
        refine Submodule.mul_induction_on hb (fun x hx y hy => ?_) fun x y hx hy => ?_
        · have hx' := Ideal.mem_map_of_mem (restrict T ⦋1⦌) hx
          rw [Ideal.map_pow] at hx'
          change D (x * y) ∈ _
          rw [hD]
          refine Ideal.add_mem _ (Ideal.mul_mem_right _ _
            (Ideal.pow_right_mono Ideal.map_comap_le (k + 1) hx')) ?_
          rw [pow_succ']
          exact Ideal.mul_mem_mul hy (ih _ hx)
        · rw [map_add]
          exact Ideal.add_mem _ hx hy)

/-- For the trivial twist, a vector field `D` acts from the right on `M` by
`m ↦ τ(b ↦ D(b) m)(1)`: one has `(a m) D = a (m D) - D(a) m`. -/
theorem eval_tau_normal {r : T.twist.R} (hr : Function.Bijective fun a : T.ring.obj ⦋1⦌ => a • r)
    (hβ : T.twist.β.hom (pureTensor (SimplexCategory.δ 2) 1 r ⊗ₜ
      pureTensor (SimplexCategory.δ 0) 1 r) = pureTensor (SimplexCategory.δ 1) 1 r)
    (D : T.ring.obj ⦋1⦌ →+ T.ring.obj ⦋0⦌)
    (hD : ∀ b b', D (b * b') = restrict T ⦋1⦌ b * D b' + restrict T ⦋1⦌ b' * D b)
    (hD' : ∀ a, D ((T.ring.map (SimplexCategory.δ (n := 0) 1)).hom a) = 0)
    (a : T.ring.obj ⦋0⦌) (m : M.obj) :
    formalShriek.eval (M.τ.hom (normal M D hD hD' (a • m) ⊗ₜ r)) 1 =
      a • formalShriek.eval (M.τ.hom (normal M D hD hD' m ⊗ₜ r)) 1 -
        D ((T.ring.map (SimplexCategory.δ (n := 0) 0)).hom a) • m := by
  let s := (T.ring.map (SimplexCategory.δ (n := 0) 0)).hom a
  have h : s • normal M D hD hD' m =
      normal M D hD hD' (a • m) + diagonal M (SimplexCategory.δ 1) (D s • m) :=
    formalShriek.ext fun b => by
      change D (b * s) • m = D b • a • m + restrict T ⦋1⦌ b • D s • m
      rw [hD, restrict_map, restrict_zero, add_smul, mul_smul, mul_comm, mul_smul, add_comm]
  have h1 : M.τ.hom ((s • normal M D hD hD' m) ⊗ₜ r) = s • M.τ.hom (normal M D hD hD' m ⊗ₜ r) :=
    map_smul M.τ.hom.hom s (normal M D hD hD' m ⊗ₜ r)
  have h2 := tauDiagonal_eq M hr (c := 1) (hβ.trans (one_smul _ _).symm) (D s • m)
  have h3 : formalShriek.eval (M.τ.hom ((s • normal M D hD hD' m) ⊗ₜ r)) 1 =
      a • formalShriek.eval (M.τ.hom (normal M D hD hD' m ⊗ₜ r)) 1 := by
    rw [h1, formalShriek.eval_smul, mul_comm]
    exact formalShriek.eval_mul _ a 1
  rw [map_one, one_smul] at h2
  rw [← h3, h, TensorProduct.add_tmul]
  exact eq_sub_of_add_eq ((congrArg (_ + ·) h2.symm).trans
    (congrArg (formalShriek.eval · 1) (map_add M.τ.hom.hom _ _)).symm)

/-- Morphisms of twisted modules commute with vector fields. -/
theorem hom_eval_tau_normal {M N : T.TwistedModule} (g : M ⟶ N) (r : T.twist.R)
    (D : T.ring.obj ⦋1⦌ →+ T.ring.obj ⦋0⦌)
    (hD : ∀ b b', D (b * b') = restrict T ⦋1⦌ b * D b' + restrict T ⦋1⦌ b' * D b)
    (hD' : ∀ a, D ((T.ring.map (SimplexCategory.δ (n := 0) 1)).hom a) = 0) (m : M.obj) :
    formalShriek.eval (N.τ.hom (normal N D hD hD' (TwistedModule.Hom.hom g m) ⊗ₜ r)) 1 =
      TwistedModule.Hom.hom g (formalShriek.eval (M.τ.hom (normal M D hD hD' m ⊗ₜ r)) 1) := by
  have h : (T.pullback (SimplexCategory.δ 1)).map (TwistedModule.Hom.hom g) (normal M D hD hD' m) =
      normal N D hD hD' (TwistedModule.Hom.hom g m) :=
    formalShriek.ext fun b => map_smul (TwistedModule.Hom.hom g).hom (D b) m
  rw [← h]
  exact congrArg (formalShriek.eval · 1)
    congr($(TwistedModule.Hom.comm g) (normal M D hD hD' m ⊗ₜ r))

end Leibniz

/-- If `V⟨2⟩ = V`, as for a point, every linear map between twisted modules is a morphism. -/
theorem exists_hom_eq (T : TwistedDescentData.{u}) (hT : Function.Injective (restrict T ⦋1⦌))
    {r : T.twist.R} (hr : Function.Bijective fun a : T.ring.obj ⦋1⦌ => a • r)
    {c : T.ring.obj ⦋2⦌} (hc : T.twist.β.hom (pureTensor (SimplexCategory.δ 2) 1 r ⊗ₜ
      pureTensor (SimplexCategory.δ 0) 1 r) = c • pureTensor (SimplexCategory.δ 1) 1 r)
    (M N : T.TwistedModule) (f : M.obj ⟶ N.obj) : ∃ g : M ⟶ N, TwistedModule.Hom.hom g = f := by
  refine ⟨⟨f, ModuleCat.MonoidalCategory.tensor_ext fun φ x => ?_⟩, rfl⟩
  obtain ⟨a, rfl⟩ := hr.2 x
  obtain ⟨m, hm⟩ : ∃ m, a • φ = diagonal M (SimplexCategory.δ 1) m := by
    refine ⟨formalShriek.eval φ a, formalShriek.ext fun b => ?_⟩
    change formalShriek.eval φ (b * a) = restrict T ⦋1⦌ b • formalShriek.eval φ a
    have hb : b = (T.ring.map (SimplexCategory.δ (n := 0) 1)).hom (restrict T ⦋1⦌ b) :=
      hT (by rw [restrict_map, restrict_zero])
    rw [← formalShriek.eval_mul, ← hb]
  have h1 : φ ⊗ₜ[T.ring.obj ⦋1⦌] (a • r) = diagonal M (SimplexCategory.δ 1) m ⊗ₜ r := by
    rw [← hm, TensorProduct.smul_tmul]
  have h2 (p : ⦋0⦌ ⟶ ⦋1⦌) (m : M.obj) :
      (T.pullback p).map f (diagonal M p m) = diagonal N p (f m) :=
    formalShriek.ext fun b => map_smul f.hom (restrict T ⦋1⦌ b) m
  change N.τ.hom (((T.pullback (SimplexCategory.δ 1)).map f ▷ T.twist.R) (φ ⊗ₜ (a • r))) =
    (T.pullback (SimplexCategory.δ 0)).map f (M.τ.hom (φ ⊗ₜ (a • r)))
  rw [h1, ModuleCat.MonoidalCategory.whiskerRight_apply, h2, tau_diagonal, tau_diagonal, h2,
    tauDiagonal_eq N hr hc, tauDiagonal_eq M hr hc, map_smul]

section Constant

variable (A : CosimplicialObject CommRingCat.{u}) (I : Ideal (A.obj ⦋0⦌))

/-- The data with the trivial twist `R = O`. -/
abbrev untwisted : TwistedDescentData.{u} :=
  ⟨A, I, structureTwist A 1 (by simp only [Units.val_one, map_one])⟩

variable {A} {κ : CommRingCat.{u}} (π : κ ⟶ A.obj ⦋0⦌)
  (hπ : π ≫ A.map (SimplexCategory.δ (n := 0) 0) = π ≫ A.map (SimplexCategory.δ (n := 0) 1))
  (W : ModuleCat.{u} κ)

theorem ideal_le_comap {n : SimplexCategory} (a : ⦋0⦌ ⟶ n) :
    I ≤ ((untwisted A I).diagonalIdeal n).comap (A.map a).hom := fun x hx => by
  have h : restrict (untwisted A I) n ((A.map a).hom x) = x :=
    (restrict_map (untwisted A I) a x).trans (restrict_zero (untwisted A I) x)
  change restrict (untwisted A I) n ((A.map a).hom x) ∈ I
  rwa [h]

/-- The isomorphism `p₁^! M ≅ p₂^! M` for the pullback `M` of a vector space: both sides are its
pullback to `V⟨2⟩`. -/
def constantIso : ((untwisted A I).pullback (SimplexCategory.δ (n := 0) 1)).obj
      ((formalShriek π I).obj W) ≅
    ((untwisted A I).pullback (SimplexCategory.δ (n := 0) 0)).obj ((formalShriek π I).obj W) :=
  (formalShriek.compIso rfl (ideal_le_comap I _)).app W ≪≫
    ((formalShriek.compIso hπ (ideal_le_comap I _)).app W).symm

theorem faceTwist_constantIso {n : SimplexCategory} (p : ⦋1⦌ ⟶ n) {a b : ⦋0⦌ ⟶ n}
    (ha : SimplexCategory.δ 1 ≫ p = a) (hb : SimplexCategory.δ 0 ≫ p = b)
    (φ : ((untwisted A I).pullback a).obj ((formalShriek π I).obj W)) (x : A.obj n)
    (y : A.obj ⦋0⦌) :
    formalShriek.eval (formalShriek.eval ((untwisted A I).faceTwist
      (ρ_ _ ≪≫ constantIso I π hπ W).hom p ha hb (φ ⊗ₜ pureTensor p 1 (1 : A.obj ⦋1⦌))) x) y =
    formalShriek.eval (formalShriek.eval φ ((A.map b).hom y * x)) 1 := by
  have h : (A.map b).hom y = (A.map p).hom ((A.map (SimplexCategory.δ (n := 0) 0)).hom y) := by
    rw [← hb]
    exact congr($(A.map_comp (SimplexCategory.δ (n := 0) 0) p) y)
  change formalShriek.eval (formalShriek.eval φ ((A.map p).hom
    ((A.map (SimplexCategory.δ (n := 0) 0)).hom y * 1 * 1) * (x * 1))) 1 = _
  rw [h, mul_one, mul_one, mul_one]

/-- The pullback of a vector space to `V`, with the trivial twist. -/
def constant : (untwisted A I).TwistedModule where
  obj := (formalShriek π I).obj W
  discrete φ := (formalShriek.exists_eval_eq_zero φ).imp fun k hk a ha =>
    formalShriek.ext fun b => hk _ (Ideal.mul_mem_left _ b ha)
  τ := ρ_ _ ≪≫ constantIso I π hπ W
  cocycle := hom_ext_structure fun φ => by
    let T := untwisted A I
    let τ := (ρ_ _ ≪≫ constantIso I π hπ W).hom
    let v (i : Fin 3) : ⦋0⦌ ⟶ ⦋2⦌ := SimplexCategory.const ⦋0⦌ ⦋2⦌ i
    change T.faceTwist τ (SimplexCategory.δ 0) (a := v 1) (b := v 2) (by decide) (by decide)
        (T.faceTwist τ (SimplexCategory.δ 2) (a := v 0) (b := v 1) (by decide) (by decide)
          (φ ⊗ₜ pureTensor (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌)) ⊗ₜ
            pureTensor (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)) =
      T.faceTwist τ (SimplexCategory.δ 1) (a := v 0) (b := v 2) (by decide) (by decide)
        (φ ⊗ₜ (structureMul A 1).hom (pureTensor (SimplexCategory.δ 2) 1 (1 : A.obj ⦋1⦌) ⊗ₜ
          pureTensor (SimplexCategory.δ 0) 1 (1 : A.obj ⦋1⦌)))
    rw [structureMul_hom, Units.val_one, one_smul]
    refine formalShriek.ext fun x => formalShriek.ext fun y => ?_
    rw [faceTwist_constantIso, faceTwist_constantIso, map_one (A.map (v 1)).hom, one_mul]
    exact (faceTwist_constantIso I π hπ W (SimplexCategory.δ 1) _ _ φ x y).symm

end Constant

section Point

/-- On a point every linear map between twisted modules for the trivial twist is a morphism. -/
theorem exists_hom_eq_of_point (k : CommRingCat.{u})
    (M N : (TwistedDescentData.mk ((Functor.const SimplexCategory).obj k) ⊥
      (structureTwist _ 1 (by simp only [Units.val_one, map_one]))).TwistedModule)
    (f : M.obj ⟶ N.obj) : ∃ g : M ⟶ N, TwistedModule.Hom.hom g = f := by
  have h1 : Function.Bijective fun a : k => a • (1 : k) := by
    simp only [smul_eq_mul, mul_one]
    exact Function.bijective_id
  exact exists_hom_eq (TwistedDescentData.mk ((Functor.const SimplexCategory).obj k) ⊥
    (structureTwist _ 1 (by simp only [Units.val_one, map_one]))) (fun _ _ h => h) h1
    (structureMul_hom (A := (Functor.const SimplexCategory).obj k) 1) M N f

/-- On a point every vector space is a twisted module for the trivial twist. -/
theorem exists_obj_iso_of_point (k : CommRingCat.{u}) (W : ModuleCat.{u} k) :
    ∃ M : (untwisted ((Functor.const SimplexCategory).obj k) ⊥).TwistedModule,
      Nonempty (M.obj ≅ W) :=
  ⟨constant (A := (Functor.const SimplexCategory).obj k) ⊥ (𝟙 k) rfl W,
    ⟨formalShriek.isoSelf fun m => ⟨1, fun a ha => by
      rw [pow_one, Ideal.mem_bot] at ha
      rw [ha, zero_smul]⟩⟩⟩

end Point

section Line

open MvPolynomial

variable (k : Type u) [CommRing k]

/-- The functions on the powers of the affine line. -/
def lineRing : CosimplicialObject CommRingCat.{u} where
  obj n := CommRingCat.of (MvPolynomial (Fin (n.len + 1)) k)
  map f := CommRingCat.ofHom (rename f.toOrderHom).toRingHom
  map_id _ := CommRingCat.hom_ext (RingHom.ext fun p => rename_id_apply p)
  map_comp f g := CommRingCat.hom_ext (RingHom.ext fun p =>
    (rename_rename f.toOrderHom g.toOrderHom p).symm)

/-- The derivative along the second factor of the plane, restricted to the diagonal. -/
def lineDerivative : (lineRing k).obj ⦋1⦌ →+ (lineRing k).obj ⦋0⦌ :=
  ((lineRing k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).hom.toAddMonoidHom.comp
    (pderiv (1 : Fin 2)).toLinearMap.toAddMonoidHom

theorem lineDerivative_mul (b b' : (lineRing k).obj ⦋1⦌) :
    lineDerivative k (b * b') =
      ((lineRing k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).hom b * lineDerivative k b' +
      ((lineRing k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).hom b' * lineDerivative k b := by
  let σ := ((lineRing k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).hom
  have h := Derivation.leibniz (pderiv (R := k) (1 : Fin 2)) b b'
  exact (congrArg σ h).trans
    ((map_add σ _ _).trans (congrArg₂ (· + ·) (map_mul σ _ _) (map_mul σ _ _)))

theorem lineDerivative_map (a : (lineRing k).obj ⦋0⦌) :
    lineDerivative k (((lineRing k).map (SimplexCategory.δ (n := 0) 1)).hom a) = 0 := by
  have h : pderiv (R := k) (1 : Fin 2)
      (rename (SimplexCategory.δ (n := 0) 1).toOrderHom a) = 0 := by
    induction a using MvPolynomial.induction_on with
    | C c => rw [rename_C, pderiv_C]
    | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
    | mul_X p i hp =>
      have hi : (SimplexCategory.δ (n := 0) 1).toOrderHom i ≠ 1 := by
        rw [Subsingleton.elim (α := Fin 1) i 0]
        decide
      rw [map_mul, rename_X, Derivation.leibniz, hp, pderiv_X, Pi.single_eq_of_ne hi, smul_zero,
        smul_zero, add_zero]
  exact (congrArg ((lineRing k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).hom h).trans (map_zero _)

theorem lineDerivative_X :
    lineDerivative k (((lineRing k).map (SimplexCategory.δ (n := 0) 0)).hom
      (X (0 : Fin 1) : MvPolynomial (Fin 1) k)) = 1 := by
  have h : pderiv (R := k) (1 : Fin 2) (rename (SimplexCategory.δ (n := 0) 0).toOrderHom
      (X (0 : Fin 1) : MvPolynomial (Fin 1) k)) = 1 := by
    rw [rename_X]
    exact pderiv_X_self 1
  exact (congrArg ((lineRing k).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)).hom h).trans (map_one _)

/-- The coordinate of the affine line. -/
def coordinate : (lineRing k).obj ⦋0⦌ := (X (0 : Fin 1) : MvPolynomial (Fin 1) k)

variable {k} {I : Ideal ((lineRing k).obj ⦋0⦌)} (M : (untwisted (lineRing k) I).TwistedModule)

/-- On the affine line the derivative acts on a twisted module for the trivial twist as on a right
module over the Weyl algebra: `(x m) D = x (m D) - m`. -/
theorem exists_weyl : ∃ D : M.obj → M.obj,
    ∀ m, D (coordinate k • m) = coordinate k • D m - m := by
  have h1 : Function.Bijective fun a : (lineRing k).obj ⦋1⦌ => a • (1 : (lineRing k).obj ⦋1⦌) := by
    simp only [smul_eq_mul, mul_one]
    exact Function.bijective_id
  refine ⟨fun m => formalShriek.eval (M.τ.hom (normal M (lineDerivative k) (lineDerivative_mul k)
    (lineDerivative_map k) m ⊗ₜ (1 : (lineRing k).obj ⦋1⦌))) 1, fun m => ?_⟩
  have h := eval_tau_normal M (r := (1 : (lineRing k).obj ⦋1⦌)) h1
    ((structureMul_hom 1).trans (one_smul _ _)) (lineDerivative k) (lineDerivative_mul k)
    (lineDerivative_map k) (coordinate k) m
  rw [coordinate, lineDerivative_X, one_smul] at h
  exact h

variable (k) in
/-- `X` and `V` agree up to topologically nilpotent functions only: the ideal of the origin in the
formal line is not nilpotent. -/
theorem exists_not_isNilpotent [Nontrivial k] :
    ∃ T : TwistedDescentData.{u}, ¬ IsNilpotent T.ideal := by
  refine ⟨untwisted (lineRing k) (Ideal.span {coordinate k}), fun ⟨n, hn⟩ => ?_⟩
  rw [Ideal.span_singleton_pow, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at hn
  have h : (X (0 : Fin 1) : MvPolynomial (Fin 1) k) ^ n = 0 := hn
  rw [X_pow_eq_monomial, monomial_eq_zero] at h
  exact one_ne_zero h

variable (k) in
/-- The delta functions at the origin are a nonzero twisted module on the formal line. -/
theorem exists_nontrivial [Nontrivial k] :
    ∃ M : (untwisted (lineRing k) (Ideal.span {coordinate k})).TwistedModule,
      Nontrivial M.obj := by
  let π : CommRingCat.of k ⟶ (lineRing k).obj ⦋0⦌ := CommRingCat.ofHom C
  refine ⟨constant _ π (CommRingCat.hom_ext (RingHom.ext fun a => (rename_C _ a).trans
    (rename_C _ a).symm)) (ModuleCat.of k k), ⟨formalShriek.mk
      (constantCoeff (σ := Fin 1) (R := k)).toAddMonoidHom (fun a b => ?_) ⟨1, fun b hb => ?_⟩, 0,
        fun h => ?_⟩⟩
  · exact (map_mul (constantCoeff (σ := Fin 1) (R := k)) (C a) b).trans
      (congrArg (· * constantCoeff b) (constantCoeff_C _ a))
  · rw [pow_one, Ideal.mem_span_singleton] at hb
    obtain ⟨q, rfl⟩ := hb
    exact (map_mul (constantCoeff (σ := Fin 1) (R := k)) (X 0) q).trans
      (by rw [constantCoeff_X, zero_mul])
  · have h1 : constantCoeff (1 : MvPolynomial (Fin 1) k) = 0 := congrArg (formalShriek.eval · 1) h
    rw [map_one] at h1
    exact one_ne_zero h1

end Line

end ComplementaryLemmas.TwistedCrystalTests

end
