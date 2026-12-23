import Canon.AlgebraicGeometry.Prestack.DeformationTheory
import Canon.AlgebraicGeometry.Prestack.DeformationTheory.Sanity

universe u

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace RT.Witnesses.AlgebraicGeometry.Prestack.DeformationTheory

/-- The opposite action of a commutative ring. -/
abbrev opModule (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] : Module Rᵐᵒᵖ V :=
  Module.compHom V ((RingHom.id R).fromOpposite mul_comm)

attribute [local instance] opModule

/-- The opposite action is the action. -/
local instance (R V : Type u) [CommRing R] [AddCommGroup V] [Module R V] : IsCentralScalar R V :=
  ⟨fun _ _ => rfl⟩

theorem op_smul_eq {R : CommRingCat.{u}} {V : ModuleCat.{u} R} (r : R) (v : V) :
    MulOpposite.op r • v = r • v :=
  rfl

variable {k : Type u} [Field k]

/-- `M ⊕ W ⊕ (M ⊗_R V)`, a module over `R ⊕ V` by
`(r, v)(m, w, t) = (r m, r w, r t + m ⊗ v)`. -/
structure Slot (R : CommRingCat.{u}) (V M W : ModuleCat.{u} R) where
  /-- The `M` component. -/
  m : M
  /-- The `W` component. -/
  w : W
  /-- The `M ⊗_R V` component. -/
  t : M ⊗[R] V

namespace Slot

variable {R : CommRingCat.{u}} {V M W : ModuleCat.{u} R}

theorem ext' {s s' : Slot R V M W} (hm : s.m = s'.m) (hw : s.w = s'.w) (ht : s.t = s'.t) :
    s = s' := by
  cases s; cases s'; cases hm; cases hw; cases ht; rfl

/-- `Slot ≃ M × W × (M ⊗ V)`. -/
def equiv : Slot R V M W ≃ M × W × (M ⊗[R] V) where
  toFun s := (s.m, s.w, s.t)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance : AddCommGroup (Slot R V M W) := equiv.addCommGroup

noncomputable instance : Module (TrivSqZeroExt R V) (Slot R V M W) where
  smul x s := ⟨x.fst • s.m, x.fst • s.w, x.fst • s.t + s.m ⊗ₜ x.snd⟩
  one_smul s := ext' (one_smul R s.m) (one_smul R s.w) (by
    change (1 : R) • s.t + s.m ⊗ₜ (0 : V) = s.t
    rw [one_smul, TensorProduct.tmul_zero, add_zero])
  mul_smul x y s := ext' (mul_smul x.fst y.fst s.m) (mul_smul x.fst y.fst s.w) (by
    change (x.fst * y.fst) • s.t + s.m ⊗ₜ (x.fst • y.snd + MulOpposite.op y.fst • x.snd) =
      x.fst • (y.fst • s.t + s.m ⊗ₜ y.snd) + (y.fst • s.m) ⊗ₜ x.snd
    rw [op_smul_eq, TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul,
      smul_add, mul_smul, ← TensorProduct.smul_tmul']
    abel)
  smul_zero x := ext' (smul_zero x.fst) (smul_zero x.fst) (by
    change x.fst • (0 : M ⊗[R] V) + (0 : M) ⊗ₜ x.snd = 0
    rw [smul_zero, TensorProduct.zero_tmul, add_zero])
  smul_add x s s' := ext' (smul_add x.fst s.m s'.m) (smul_add x.fst s.w s'.w) (by
    change x.fst • (s.t + s'.t) + (s.m + s'.m) ⊗ₜ x.snd =
      (x.fst • s.t + s.m ⊗ₜ x.snd) + (x.fst • s'.t + s'.m ⊗ₜ x.snd)
    rw [smul_add, TensorProduct.add_tmul]
    abel)
  add_smul x y s := ext' (add_smul x.fst y.fst s.m) (add_smul x.fst y.fst s.w) (by
    change (x.fst + y.fst) • s.t + s.m ⊗ₜ (x.snd + y.snd) =
      (x.fst • s.t + s.m ⊗ₜ x.snd) + (y.fst • s.t + s.m ⊗ₜ y.snd)
    rw [add_smul, TensorProduct.tmul_add]
    abel)
  zero_smul s := ext' (zero_smul R s.m) (zero_smul R s.w) (by
    change (0 : R) • s.t + s.m ⊗ₜ (0 : V) = 0
    rw [zero_smul, TensorProduct.tmul_zero, add_zero])

/-- `(r, v) ∈ R ⊕ V`. -/
def mkT (r : R) (v : V) : TrivSqZeroExt R V := (r, v)

/-- A map of slots, componentwise. -/
noncomputable def hom {R' : CommRingCat.{u}} {V' M' W' : ModuleCat.{u} R'} (a : M →+ M')
    (b : W →+ W') (c : M ⊗[R] V →+ M' ⊗[R'] V') : Slot R V M W →+ Slot R' V' M' W' :=
  AddMonoidHom.mk' (fun s => ⟨a s.m, b s.w, c s.t⟩) fun s s' =>
    ext' (map_add a s.m s'.m) (map_add b s.w s'.w) (map_add c s.t s'.t)

theorem hom_smul {R' : CommRingCat.{u}} {V' M' W' : ModuleCat.{u} R'} (φ : R →+* R')
    (β : V →+ V') (a : M →+ M') (b : W →+ W') (c : M ⊗[R] V →+ M' ⊗[R'] V')
    (ha : ∀ (r : R) m, a (r • m) = φ r • a m) (hb : ∀ (r : R) w, b (r • w) = φ r • b w)
    (hc : ∀ (r : R) t, c (r • t) = φ r • c t) (hct : ∀ m v, c (m ⊗ₜ v) = a m ⊗ₜ β v)
    (x : TrivSqZeroExt R V) (s : Slot R V M W) :
    hom a b c (x • s) = mkT (φ x.fst) (β x.snd) • hom a b c s :=
  ext' (ha x.fst s.m) (hb x.fst s.w) (by
    change c (x.fst • s.t + s.m ⊗ₜ x.snd) = φ x.fst • c s.t + a s.m ⊗ₜ β x.snd
    rw [map_add, hc, hct])

/-- `(m, w, t) ↦ m`. -/
noncomputable def fstHom : Slot R V M W →+ M :=
  AddMonoidHom.mk' Slot.m fun _ _ => rfl

/-- `m ↦ (m, 0, 0)`. -/
noncomputable def inlHom : M →+ Slot R V M W :=
  AddMonoidHom.mk' (fun m => ⟨m, 0, 0⟩) fun _ _ =>
    ext' rfl (add_zero 0).symm (add_zero 0).symm

theorem decomp (s : Slot R V M W) :
    s = (⟨s.m, 0, 0⟩ : Slot R V M W) + ⟨0, s.w, 0⟩ + ⟨0, 0, s.t⟩ :=
  ext' (by change s.m = s.m + 0 + 0; rw [add_zero, add_zero])
    (by change s.w = 0 + s.w + 0; rw [zero_add, add_zero])
    (by change s.t = 0 + 0 + s.t; rw [zero_add, zero_add])

end Slot

/-- `M ⊗_R V → M' ⊗_{R'} V'` from maps semilinear along `φ : R → R'`. -/
noncomputable def tensorSemi {R R' : CommRingCat.{u}} (φ : R ⟶ R') {M V : ModuleCat.{u} R}
    {M' V' : ModuleCat.{u} R'} (a : M →+ M') (ha : ∀ (r : R) m, a (r • m) = φ.hom r • a m)
    (b : V →+ V') (hb : ∀ (r : R) v, b (r • v) = φ.hom r • b v) : M ⊗[R] V →+ M' ⊗[R'] V' :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun m => AddMonoidHom.mk' (fun v => a m ⊗ₜ b v) fun v v' => by
      rw [map_add, TensorProduct.tmul_add]) fun m m' => AddMonoidHom.ext fun v => by
      change a (m + m') ⊗ₜ b v = a m ⊗ₜ b v + a m' ⊗ₜ b v
      rw [map_add, TensorProduct.add_tmul])
    fun r m v => by
      change a (r • m) ⊗ₜ b v = a m ⊗ₜ b (r • v)
      rw [ha, hb, TensorProduct.smul_tmul]

theorem tensorSemi_tmul {R R' : CommRingCat.{u}} (φ : R ⟶ R') {M V : ModuleCat.{u} R}
    {M' V' : ModuleCat.{u} R'} (a : M →+ M') (ha : ∀ (r : R) m, a (r • m) = φ.hom r • a m)
    (b : V →+ V') (hb : ∀ (r : R) v, b (r • v) = φ.hom r • b v) (m : M) (v : V) :
    tensorSemi φ a ha b hb (m ⊗ₜ v) = a m ⊗ₜ b v :=
  rfl

theorem tensorSemi_smul {R R' : CommRingCat.{u}} (φ : R ⟶ R') {M V : ModuleCat.{u} R}
    {M' V' : ModuleCat.{u} R'} (a : M →+ M') (ha : ∀ (r : R) m, a (r • m) = φ.hom r • a m)
    (b : V →+ V') (hb : ∀ (r : R) v, b (r • v) = φ.hom r • b v) (r : R) (t : M ⊗[R] V) :
    tensorSemi φ a ha b hb (r • t) = φ.hom r • tensorSemi φ a ha b hb t := by
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero, map_zero, smul_zero]
  | tmul m v =>
    rw [TensorProduct.smul_tmul', tensorSemi_tmul, tensorSemi_tmul, ha,
      TensorProduct.smul_tmul']
  | add t t' ht ht' => rw [smul_add, map_add, ht, ht', map_add, smul_add]

/-- `W` in degree `-1` only: `PLift (j = 0) → W`. -/
noncomputable abbrev wMod (A : Under (CommRingCat.of k)) (W : ModuleCat.{u} A.right) (j : ℕ) :
    ModuleCat.{u} A.right :=
  ModuleCat.of A.right (PLift (j = 0) → W)

/-- The trivial square-zero extension `A ⊕ V`, as a `k`-algebra. -/
noncomputable def sqzAlg (A : Under (CommRingCat.of k)) (V : ModuleCat.{u} A.right) :
    Under (CommRingCat.of k) :=
  Under.mk ((A.hom : CommRingCat.of k ⟶ A.right) ≫
    CommRingCat.ofHom (TrivSqZeroExt.inlHom A.right V))

/-- The slot as a module over `(sqzAlg A V).right = A ⊕ V`. -/
noncomputable def slotMod (A : Under (CommRingCat.of k)) (V M W : ModuleCat.{u} A.right) :
    ModuleCat.{u} (sqzAlg A V).right :=
  letI : Module (sqzAlg A V).right (Slot A.right V M W) :=
    inferInstanceAs (Module (TrivSqZeroExt A.right V) (Slot A.right V M W))
  ModuleCat.of _ (Slot A.right V M W)

/-- A presented `A`-module: a ring map `g : R → A` and an `R`-module `N`, standing for
`A ⊗_R N`. -/
structure PMod (A : Under (CommRingCat.of k)) : Type (u + 1) where
  /-- The ring over which the module is given. -/
  R : CommRingCat.{u}
  /-- The map to `A`. -/
  g : R ⟶ A.right
  /-- The module over `R`. -/
  N : ModuleCat.{u} R

/-- The `A`-module `A ⊗_R N` that is presented. -/
noncomputable def PMod.real {A : Under (CommRingCat.of k)} (X : PMod A) :
    ModuleCat.{u} A.right :=
  letI : Algebra X.R A.right := X.g.hom.toAlgebra
  ModuleCat.of A.right (A.right ⊗[X.R] X.N)

/-- Maps of presented modules are the maps of the modules presented. -/
noncomputable instance (A : Under (CommRingCat.of k)) : Category.{u} (PMod A) where
  Hom X Y := X.real ⟶ Y.real
  id X := 𝟙 X.real
  comp {X Y Z} f g :=
    @CategoryStruct.comp (ModuleCat.{u} A.right) _ X.real Y.real Z.real f g
  id_comp {X Y} f := @Category.id_comp (ModuleCat.{u} A.right) _ X.real Y.real f
  comp_id {X Y} f := @Category.comp_id (ModuleCat.{u} A.right) _ X.real Y.real f
  assoc {W X Y Z} f g h :=
    @Category.assoc (ModuleCat.{u} A.right) _ W.real X.real Y.real Z.real f g h

/-- `(R, g, N) ↦ A ⊗_R N`. -/
noncomputable def realFunctor (A : Under (CommRingCat.of k)) :
    PMod A ⥤ ModuleCat.{u} A.right where
  obj X := X.real
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- A presented module over `k`, `0`. -/
noncomputable abbrev zK (A : Under (CommRingCat.of k)) : PMod A :=
  ⟨CommRingCat.of k, A.hom, ModuleCat.of k PUnit.{u + 1}⟩

/-- `A ⊗_R N` is `0` when `N` is. -/
theorem real_subsingleton {A : Under (CommRingCat.of k)} (X : PMod A) (hX : Subsingleton X.N) :
    Subsingleton X.real := by
  letI : Algebra X.R A.right := X.g.hom.toAlgebra
  have h : ∀ z : A.right ⊗[X.R] X.N, z = 0 := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rfl
    | tmul a n =>
      obtain rfl : n = 0 := hX.elim _ _
      exact TensorProduct.tmul_zero _ _
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h x).trans (h y).symm⟩

theorem zK_subsingleton (A : Under (CommRingCat.of k)) : Subsingleton (zK A).real :=
  real_subsingleton (zK A) (inferInstance : Subsingleton PUnit.{u + 1})

/-- A graded square-zero connective `k`-algebra: `R` in degree `0` and the `R`-module
`M j` in degree `-(j+1)`. -/
structure SqZero.Obj (k : Type u) [Field k] : Type (u + 1) where
  /-- The algebra in degree `0`. -/
  R : Under (CommRingCat.of k)
  /-- The module in degree `-(j+1)`. -/
  M : ℕ → ModuleCat.{u} R.right

/-- Amplitude-`[-1, 0]` presented modules `(N^0, N^{-1})` over `H^0(A) = R`. -/
abbrev GMod (A : SqZero.Obj k) : Type (u + 1) := PMod A.R × PMod A.R

/-- `H^i(H^0(A) ⊗_A N) = N^i`. -/
noncomputable def gCoh (A : SqZero.Obj k) (i : ℤ) : GMod A ⥤ ModuleCat.{u} A.R.right :=
  match i with
  | .ofNat 0 => CategoryTheory.Prod.fst (PMod A.R) (PMod A.R) ⋙ realFunctor A.R
  | .negSucc 0 => CategoryTheory.Prod.snd (PMod A.R) (PMod A.R) ⋙ realFunctor A.R
  | _ => (Functor.const _).obj (ModuleCat.of A.R.right PUnit.{u + 1})


end RT.Witnesses.AlgebraicGeometry.Prestack.DeformationTheory
