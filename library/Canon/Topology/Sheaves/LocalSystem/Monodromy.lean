import Canon.Geometry.Manifold.RiemannSurface
import Canon.Topology.Sheaves.LocalSystem
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Topology.Sheaves.Forget
import Mathlib.Topology.Sheaves.LocalPredicate


universe u

open CategoryTheory TopologicalSpace Opposite

noncomputable section

def Module.End.zariskiClosure {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Set (Module.End R M)) : Set (Module.End R M) :=
  {g | ∀ φ ∈ Algebra.adjoin R (Set.range fun ℓ : Module.Dual R (Module.End R M) =>
    (ℓ : Module.End R M → R)), (∀ s ∈ S, φ s = 0) → φ g = 0}

def IsNilpotent.logOneAdd {A : Type*} [Ring A] [Module ℚ A] (a : A) : A :=
  ∑ i ∈ Finset.range (nilpotencyClass a), ((-1 : ℚ) ^ i / (i + 1)) • a ^ (i + 1)

abbrev OuterAut (Γ : Type*) [Group Γ] : Type _ :=
  MulAut Γ ⧸ Subgroup.normalClosure (Set.range (MulAut.conj : Γ →* MulAut Γ))

namespace TopCat

variable {X : TopCat.{u}}

namespace Sheaf

variable {k : Type u} [Field k]

def IsLocalSystemOfRank (F : X.Sheaf (ModuleCat.{u} k)) (n : ℕ) : Prop :=
  ∀ x : X, ∃ U : Opens X, x ∈ U ∧ Nonempty (U.sheafRestrict.obj F ≅
    (constantSheaf (Opens.grothendieckTopology U) (ModuleCat.{u} k)).obj
      (ModuleCat.of k (Fin n → k)))

variable (k X) in
def locallyConstant : ObjectProperty (X.Sheaf (ModuleCat.{u} k)) := fun F => F.IsLocallyConstant

end Sheaf

abbrev LocallyConstantSheaves (k : Type u) [Field k] (X : TopCat.{u}) : Type _ :=
  (Sheaf.locallyConstant X k).FullSubcategory

structure FiberMonodromy {E S : TopCat.{u}} (f : E ⟶ S) (t : S) (x : {e : E // f e = t}) where
  toHom : FundamentalGroup S t →* OuterAut (FundamentalGroup {e : E // f e = t} x)
  isTransport : ∀ γ : Path t t, ∃ (Φ : C(unitInterval × {e : E // f e = t}, E))
    (h : C({e : E // f e = t}, {e : E // f e = t})) (c : Path x (h x))
    (ψ : MulAut (FundamentalGroup {e : E // f e = t} x)),
    (∀ s z, f (Φ (s, z)) = γ s) ∧ (∀ z, Φ (0, z) = z.1) ∧ (∀ z, (h z).1 = Φ (1, z)) ∧
    (∀ δ, ψ δ = FundamentalGroup.fundamentalGroupMulEquivOfPath c.symm
      (FundamentalGroup.map h x δ)) ∧
    (QuotientGroup.mk ψ : OuterAut _) = toHom (FundamentalGroup.fromPath (.mk γ))

section ArcSystem

open Set Metric
open scoped Manifold ContDiff

/-- An **arc system** for finitely many points `p i` of a Riemann surface `C`, the punctures, and a
base point `o` of the surface without them.  It consists of closed discs about the punctures, which
are disjoint from each other, and of arcs of the punctured surface that lead from `o` to boundary
points of the discs.  The arcs are simple, they meet each other only in `o`, and they meet the discs
only in their end points; in particular `o` lies in no disc.  The loop of a puncture is the boundary
of its disc, run through once in the positive sense from the end point of the arc.

See more: rudolph-algebraic-functions-closed p.10
Convention: the punctures lie on any Riemann surface, in the source on the complex line; the disc about `p i` is the closed unit disc of a holomorphic coordinate which vanishes at `p i`, and the positive sense is the counterclockwise one of the coordinate. -/
structure ArcSystem {C : Type u} [TopologicalSpace C] [ChartedSpace ℂ C] [RiemannSurface C]
    {ι : Type*} [Finite ι] (p : ι → C) (o : ↥(range p)ᶜ) where
  /-- The point of the boundary of the disc in which the arc ends. -/
  point : ι → ↥(range p)ᶜ
  /-- The arc from the base point to the disc. -/
  arc : ∀ i, Path o (point i)
  /-- The loop around the puncture. -/
  loop : ∀ i, Path (point i) (point i)
  /-- A coordinate about the puncture, whose closed unit disc is the disc. -/
  coord : ι → OpenPartialHomeomorph C ℂ
  coord_mem_maximalAtlas : ∀ i, coord i ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω C
  closedBall_subset_target : ∀ i, closedBall 0 1 ⊆ (coord i).target
  coord_symm_zero : ∀ i, (coord i).symm 0 = p i
  /-- The loop is the boundary of the disc. -/
  coe_loop : ∀ i t, (loop i t : C) = (coord i).symm (Circle.exp (2 * Real.pi * t))
  /-- The discs are disjoint. -/
  disjoint_disc : ∀ i j, i ≠ j →
    Disjoint ((coord i).symm '' closedBall 0 1) ((coord j).symm '' closedBall 0 1)
  /-- The arcs are simple. -/
  injective_arc : ∀ i, Function.Injective (arc i)
  /-- The arcs meet each other only in the base point. -/
  eq_zero_of_arc_eq_arc : ∀ i j s t, i ≠ j → arc i s = arc j t → s = 0
  /-- The arcs meet the discs only in their end points. -/
  eq_one_of_arc_mem_disc : ∀ i j t, (arc i t : C) ∈ (coord j).symm '' closedBall 0 1 → i = j ∧ t = 1

variable {C : Type u} [TopologicalSpace C] [ChartedSpace ℂ C] [RiemannSurface C] {ι : Type*}
  [Finite ι] {p : ι → C} {o : ↥(range p)ᶜ}

/-- The **meridian** of the puncture `p i` that belongs to an arc system: the element of the
fundamental group of the punctured surface given by the loop which runs along the arc, once around
the puncture, and back along the arc.

See more: rudolph-algebraic-functions-closed p.10 -/
def ArcSystem.meridian (A : ArcSystem p o) (i : ι) : FundamentalGroup ↥(range p)ᶜ o :=
  FundamentalGroup.fromPath (.mk ((A.arc i).trans ((A.loop i).trans (A.arc i).symm)))

/-- The monodromy operator of a sheaf on the punctured surface, with parallel transport `T`, along
the meridian of the puncture `p i`. -/
def Sheaf.Transport.arcMonodromy {k : Type u} [CommRing k]
    {F : (TopCat.of ↥(range p)ᶜ).Sheaf (ModuleCat.{u} k)} (T : F.Transport) (A : ArcSystem p o)
    (i : ι) : Module.End k (F.presheaf.stalk o) :=
  T.monodromy o (A.meridian i)

end ArcSystem

namespace Sheaf.Transport

variable {k : Type u} [CommRing k] {F : X.Sheaf (ModuleCat.{u} k)}

def monodromyGroup (T : F.Transport) (x₀ : X) :
    Set (LinearMap.GeneralLinearGroup k (F.presheaf.stalk x₀)) :=
  {g | (g : Module.End k (F.presheaf.stalk x₀)) ∈
    Module.End.zariskiClosure (Set.range (T.monodromy x₀))}

end Sheaf.Transport

end TopCat

namespace Representation

variable {X : TopCat.{u}} {k : Type u} [CommRing k] {V : Type u} [AddCommGroup V] [Module k V]
  {x₀ : X}

def localSystemSections (σ : Representation k (FundamentalGroup X x₀) V) (U : Opens X) :
    Submodule k (∀ y : U, Path.Homotopic.Quotient x₀ y.1 → V) where
  carrier := {f | (∀ (y : U) (g : FundamentalGroup X x₀) (γ : Path.Homotopic.Quotient x₀ y.1),
      f y (g.toPath.trans γ) = σ g⁻¹ (f y γ)) ∧
    ∀ y : U, ∃ W : Opens X, y.1 ∈ W ∧ W ≤ U ∧ ∀ (y₁ y₂ : U) (β : Path y₁.1 y₂.1),
      (∀ t, β t ∈ W) → ∀ γ, f y₂ (γ.trans (.mk β)) = f y₁ γ}
  zero_mem' := show _ ∧ _ from
    ⟨fun _ _ _ => (map_zero _).symm, fun y => ⟨U, y.2, le_rfl, fun _ _ _ _ _ => rfl⟩⟩
  add_mem' := by
    rintro f f' ⟨hf, hf'⟩ ⟨hg, hg'⟩
    refine show _ ∧ _ from ⟨fun y g γ => by simp only [Pi.add_apply, hf, hg, map_add], fun y => ?_⟩
    obtain ⟨W, hW, hWU, h⟩ := hf' y
    obtain ⟨W', hW', -, h'⟩ := hg' y
    exact ⟨W ⊓ W', ⟨hW, hW'⟩, inf_le_left.trans hWU, fun y₁ y₂ β hβ γ => by
      simp only [Pi.add_apply, h y₁ y₂ β (fun t => (hβ t).1), h' y₁ y₂ β (fun t => (hβ t).2)]⟩
  smul_mem' := by
    rintro c f ⟨hf, hf'⟩
    refine show _ ∧ _ from ⟨fun y g γ => by simp only [Pi.smul_apply, hf, map_smul], fun y => ?_⟩
    obtain ⟨W, hW, hWU, h⟩ := hf' y
    exact ⟨W, hW, hWU, fun y₁ y₂ β hβ γ => by simp only [Pi.smul_apply, h y₁ y₂ β hβ]⟩

def localSystemPredicate (σ : Representation k (FundamentalGroup X x₀) V) :
    TopCat.LocalPredicate fun y : X => Path.Homotopic.Quotient x₀ y → V where
  pred {U} f := f ∈ σ.localSystemSections U
  res {U U'} i f := by
    rintro ⟨hf, hf'⟩
    refine show _ ∧ _ from ⟨fun y g γ => hf (i y) g γ, fun y => ?_⟩
    obtain ⟨W, hW, -, h⟩ := hf' (i y)
    exact ⟨W ⊓ U, ⟨hW, y.2⟩, inf_le_right,
      fun y₁ y₂ β hβ γ => h (i y₁) (i y₂) β (fun t => (hβ t).1) γ⟩
  locality {U} f hf := by
    refine show _ ∧ _ from ⟨fun y g γ => ?_, fun y => ?_⟩
    · obtain ⟨V', hy, i, hV, -⟩ := hf y
      exact hV ⟨y.1, hy⟩ g γ
    · obtain ⟨V', hy, i, -, hV⟩ := hf y
      obtain ⟨W, hW, hWV, h⟩ := hV ⟨y.1, hy⟩
      exact ⟨W, hW, hWV.trans i.le, fun y₁ y₂ β hβ γ =>
        h ⟨y₁.1, hWV (by simpa using hβ 0)⟩ ⟨y₂.1, hWV (by simpa using hβ 1)⟩ β hβ γ⟩

def localSystemPresheaf (σ : Representation k (FundamentalGroup X x₀) V) :
    X.Presheaf (ModuleCat.{u} k) where
  obj U := ModuleCat.of k (σ.localSystemSections U.unop)
  map {U U'} i := ModuleCat.ofHom
    { toFun := fun f => ⟨fun y => f.1 (i.unop y), σ.localSystemPredicate.res i.unop f.1 f.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := by ext; rfl
  map_comp _ _ := by ext; rfl

def localSystemSheaf (σ : Representation k (FundamentalGroup X x₀) V) : X.Sheaf (ModuleCat.{u} k) :=
  ⟨σ.localSystemPresheaf,
    (TopCat.Presheaf.isSheaf_iff_isSheaf_comp (forget (ModuleCat.{u} k)) _).mpr
    (TopCat.Presheaf.isSheaf_of_iso (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
      (TopCat.subpresheafToTypes.isSheaf σ.localSystemPredicate))⟩

end Representation

namespace CategoryTheory

variable {C : Type*} [Category C] [Preadditive C]

structure UnipotentMonodromy (F : C) where
  monodromy : Aut F
  isNilpotent : @IsNilpotent (End F) _ _ (monodromy.hom - 𝟙 _)

def UnipotentMonodromy.log [Linear ℚ C] {F : C} (M : UnipotentMonodromy F) : End F :=
  IsNilpotent.logOneAdd (A := End F) (M.monodromy.hom - 𝟙 _)

structure UnipotentMonodromicAction (Λ : Type*) [AddCommGroup Λ] (C : Type*) [Category C]
    [Preadditive C] where
  monodromy : Multiplicative Λ →* Aut (𝟭 C)
  isNilpotent : ∀ (l : Λ) (F : C),
    @IsNilpotent (End F) _ _ ((monodromy (.ofAdd l)).hom.app F - 𝟙 _)

def UnipotentMonodromicAction.logMonodromy {Λ : Type*} [AddCommGroup Λ] [Linear ℚ C]
    (M : UnipotentMonodromicAction Λ C) (l : Λ) : 𝟭 C ⟶ 𝟭 C where
  app F := IsNilpotent.logOneAdd (A := End F) ((M.monodromy (.ofAdd l)).hom.app F - 𝟙 _)
  naturality F G f := by
    have key : ∀ {Z : C} (g : ℕ → ℚ) (c : End Z) (N : ℕ), c ^ N = 0 →
        ∑ i ∈ Finset.range (nilpotencyClass c), g i • c ^ (i + 1) =
          ∑ i ∈ Finset.range N, g i • c ^ (i + 1) := by
      intro Z g c N hN
      have hle : nilpotencyClass c ≤ N := csInf_le' hN
      rw [← Finset.sum_range_add_sum_Ico _ hle, Finset.sum_eq_zero (s := Finset.Ico _ N), add_zero]
      intro i hi
      rw [pow_eq_zero_of_le (by have := (Finset.mem_Ico.1 hi).1; omega)
        (pow_nilpotencyClass ⟨N, hN⟩), smul_zero]
    have gen : ∀ (a : End F) (b : End G), IsNilpotent a → IsNilpotent b → f ≫ b = a ≫ f →
        f ≫ IsNilpotent.logOneAdd (A := End G) b = IsNilpotent.logOneAdd (A := End F) a ≫ f := by
      rintro a b ⟨p, hp⟩ ⟨q, hq⟩ hab
      have hpow : ∀ n : ℕ, f ≫ (b ^ n) = (a ^ n) ≫ f := by
        intro n
        induction n with
        | zero => simp only [pow_zero, End.one_def, Category.comp_id, Category.id_comp]
        | succ n ih =>
          rw [pow_succ, pow_succ, End.mul_def, End.mul_def, ← Category.assoc, hab, Category.assoc,
            ih, Category.assoc]
      unfold IsNilpotent.logOneAdd
      rw [key _ a (p + q) (pow_eq_zero_of_le (Nat.le_add_right p q) hp),
        key _ b (p + q) (pow_eq_zero_of_le (Nat.le_add_left q p) hq), Preadditive.comp_sum,
        Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Linear.comp_smul, Linear.smul_comp, hpow]
    exact gen _ _ (M.isNilpotent l F) (M.isNilpotent l G) ((Preadditive.comp_sub _ _ _).trans
      ((congrArg₂ (fun x y : F ⟶ G => x - y) ((M.monodromy (.ofAdd l)).hom.naturality f)
        ((Category.comp_id f).trans (Category.id_comp f).symm)).trans
          (Preadditive.sub_comp _ _ _).symm))

end CategoryTheory
