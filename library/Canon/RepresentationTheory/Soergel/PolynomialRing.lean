import Canon.RepresentationTheory.Coxeter.Realization
import Canon.RepresentationTheory.Coxeter.ReflectionRepresentation
import Canon.RepresentationTheory.Soergel.GradedBimodule
import Mathlib.Algebra.GradedMulAction
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Shift.ShiftedHom
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

universe u v

open Module CategoryTheory

namespace SymmetricAlgebra

variable (k M : Type*) [CommRing k] [AddCommGroup M] [Module k M]

/-- The `ℤ`-grading of the symmetric algebra `S(M)` with `M` in degree two: degree `2n` (`n ≥ 0`)
is `M^n`, the span of the products of `n` elements of `M`; odd and negative degrees are zero.
For `M = 𝔥^*` this is the grading of `R` with `deg 𝔥^* = 2`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
def doubledIntGrading (i : ℤ) : Submodule k (SymmetricAlgebra k M) :=
  ⨆ (n : ℕ) (_ : 2 * (n : ℤ) = i), LinearMap.range (ι k M) ^ n

/-- The pieces of `doubledIntGrading` multiply as a grading: `1` has degree `0` and
`M^n M^m ⊆ M^(n+m)`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance : SetLike.GradedMonoid (doubledIntGrading k M) where
  one_mem := Submodule.mem_iSup_of_mem 0 <| Submodule.mem_iSup_of_mem (by omega) <| by
    rw [pow_zero]; exact Submodule.mem_one.2 ⟨1, map_one _⟩
  mul_mem := fun {i j} {a b} ha hb => by
    have key : doubledIntGrading k M i * doubledIntGrading k M j ≤
        doubledIntGrading k M (i + j) := by
      simp_rw [doubledIntGrading, Submodule.iSup_mul, Submodule.mul_iSup]
      exact iSup₂_le fun n hn => iSup₂_le fun m hm =>
        le_iSup₂_of_le (n + m) (by omega) (pow_add _ n m).ge
    exact key (Submodule.mul_mem_mul ha hb)

/-- `S(M)` is a graded algebra with respect to `doubledIntGrading`: the decomposition is
the algebra map `S(M) → ⨁ᵢ S(M)ᵢ` sending `m ∈ M` to itself in degree two.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
noncomputable instance : GradedAlgebra (doubledIntGrading k M) :=
  GradedAlgebra.ofAlgHom _
    (lift (DirectSum.lof k ℤ (fun i => doubledIntGrading k M i) 2 ∘ₗ
      (ι k M).codRestrict _ fun m => Submodule.mem_iSup_of_mem 1 <|
        Submodule.mem_iSup_of_mem (by omega) (by rw [pow_one]; exact LinearMap.mem_range_self _ m)))
    (algHom_ext <| LinearMap.ext fun m =>
      show DirectSum.coeAlgHom _ (lift _ (ι k M m)) = ι k M m by
        rw [lift_ι_apply, LinearMap.comp_apply, DirectSum.lof_eq_of, DirectSum.coeAlgHom_of]
        rfl)
    fun i x => by
      obtain ⟨x, hx⟩ := x
      by_cases hi : ∃ n : ℕ, 2 * (n : ℤ) = i
      · obtain ⟨n, rfl⟩ := hi
        have hx' : x ∈ LinearMap.range (ι k M) ^ n := (iSup₂_le fun m hm => by
          obtain rfl : m = n := by omega
          exact le_rfl : doubledIntGrading k M (2 * n) ≤ LinearMap.range (ι k M) ^ n) hx
        have emb : ∀ (l : ℕ) (y : SymmetricAlgebra k M), y ∈ LinearMap.range (ι k M) ^ l →
            y ∈ doubledIntGrading k M (2 * l) := fun l y hy =>
          Submodule.mem_iSup_of_mem l (Submodule.mem_iSup_of_mem rfl hy)
        revert hx
        induction hx' using Submodule.pow_induction_on_left' with
        | algebraMap r =>
          intro hx
          rw [AlgHom.commutes, DirectSum.algebraMap_apply]
          exact DirectSum.of_eq_of_gradedMonoid_eq
            (Sigma.subtype_ext (by dsimp only [GradedMonoid.mk]; omega) rfl)
        | add x y l hx hy ihx ihy =>
          intro h
          rw [map_add, ihx (emb l x hx), ihy (emb l y hy), ← map_add]
          rfl
        | mem_mul m hm l x hx ih =>
          intro h
          obtain ⟨m, rfl⟩ := hm
          rw [map_mul, ih (emb l x hx), lift_ι_apply, LinearMap.comp_apply, DirectSum.lof_eq_of,
            DirectSum.of_mul_of]
          exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext
            (by dsimp only [GradedMonoid.mk]; omega)
            (by simp only [GradedMonoid.mk, SetLike.coe_gMul]
                exact congrArg (· * x) (LinearMap.codRestrict_apply _ _ m)))
      · obtain rfl : x = 0 := (Submodule.mem_bot k).1
          ((iSup₂_le fun n hn => (hi ⟨n, hn⟩).elim : doubledIntGrading k M i ≤ ⊥) hx)
        exact (map_zero _).trans (map_zero (DirectSum.of _ i)).symm

end SymmetricAlgebra

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

/-- The action of `W` on `R = S(𝔥^*)` by algebra automorphisms extending the contragredient action
on `𝔥^*`, `(w γ)(v) = γ(w⁻¹ v)`; for a simple reflection `s(γ) = γ - ⟨α_s^∨, γ⟩ α_s`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
noncomputable def polynomialAction :
    W →* (SymmetricAlgebra k (Dual k h) ≃ₐ[k] SymmetricAlgebra k (Dual k h)) :=
  (AlgEquiv.algHomUnitsEquiv k _).toMonoidHom.comp <| MonoidHom.toHomUnits
    { toFun := fun w => SymmetricAlgebra.lift
        (SymmetricAlgebra.ι k (Dual k h) ∘ₗ (P.representation cs).dual w)
      map_one' := SymmetricAlgebra.algHom_ext (LinearMap.ext fun γ ↦ by
        simp only [map_one, SymmetricAlgebra.lift_comp_ι, LinearMap.coe_comp, Function.comp_apply,
          End.one_apply, LinearMap.coe_coe, AlgHom.one_apply])
      map_mul' := fun w w' => SymmetricAlgebra.algHom_ext (LinearMap.ext fun γ ↦ by
        simp only [map_mul, SymmetricAlgebra.lift_comp_ι, LinearMap.coe_comp, Function.comp_apply,
          End.mul_apply, LinearMap.coe_coe, AlgHom.mul_apply, SymmetricAlgebra.lift_ι_apply]) }

/-- `w ∈ W` acts on `R` as the algebra map extending `γ ↦ w γ` on `𝔥^*`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
@[simp] theorem polynomialAction_apply (w : W) (r : SymmetricAlgebra k (Dual k h)) :
    P.polynomialAction cs w r = SymmetricAlgebra.lift
      (SymmetricAlgebra.ι k (Dual k h) ∘ₗ (P.representation cs).dual w) r := rfl

/-- Over a field, `w` acts on `R` as `Representation.polynomialAction` of the realization's
representation on `𝔥` (`Canon.RepresentationTheory.Coxeter.ReflectionRepresentation`).
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
theorem polynomialAction_toAlgHom {K : Type*} [Field K] [Module K h] [Module.Free K h]
    [Module.Finite K h] (Q : M.Realization K h) (w : W) :
    (Q.polynomialAction cs w : SymmetricAlgebra K (Dual K h) →ₐ[K] SymmetricAlgebra K (Dual K h)) =
      (Q.representation cs).polynomialAction w := rfl

end CoxeterMatrix.Realization

variable {k : Type*} {R : Type u} [CommRing k] [Ring R] [Algebra k R]

/-- A graded left module over the `ℤ`-graded `k`-algebra `(R, 𝒜)`: a left `R`-module with an
internal direct-sum decomposition `M = ⨁ᵢ Mᵢ` into additive subgroups with `𝒜ᵢ Mⱼ ⊆ Mᵢ₊ⱼ`.
For `R = S(𝔥^*)` with `doubledIntGrading` these are the objects of `R-Mod`. (Named apart from
Mathlib's `GradedModule` namespace, which concerns internally graded modules.)
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
structure GradedLeftModule (𝒜 : ℤ → Submodule k R) [GradedAlgebra 𝒜] where
  /-- The underlying left `R`-module. -/
  mod : ModuleCat.{v} R
  /-- The graded pieces `Mᵢ`. -/
  grading : ℤ → AddSubgroup mod
  /-- `M = ⨁ᵢ Mᵢ` internally. -/
  isInternal : DirectSum.IsInternal grading
  /-- The action has degree zero: `𝒜ᵢ Mⱼ ⊆ Mᵢ₊ⱼ`. -/
  smul_mem : ∀ {i j : ℤ} {r : R} {m : mod}, r ∈ 𝒜 i → m ∈ grading j → r • m ∈ grading (i + j)

namespace GradedLeftModule

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

/-- A morphism of graded `R`-modules: an `R`-linear map preserving degrees, `f(Mᵢ) ⊆ Nᵢ`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
@[ext]
structure Hom (M N : GradedLeftModule.{u, v} 𝒜) where
  /-- The underlying `R`-linear map. -/
  hom : M.mod ⟶ N.mod
  /-- The map preserves the grading. -/
  map_mem : ∀ {i : ℤ} {m : M.mod}, m ∈ M.grading i → hom.hom m ∈ N.grading i

/-- Graded `R`-modules with degree-preserving `R`-linear maps form a category (`R-Mod`).
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance category : Category (GradedLeftModule.{u, v} 𝒜) where
  Hom := Hom
  id M := ⟨𝟙 M.mod, fun h => h⟩
  comp f g := ⟨f.hom ≫ g.hom, fun h => g.map_mem (f.map_mem h)⟩
  id_comp f := Hom.ext (Category.id_comp f.hom)
  comp_id f := Hom.ext (Category.comp_id f.hom)
  assoc f g h := Hom.ext (Category.assoc f.hom g.hom h.hom)

/-- The pieces of a graded module are graded in Mathlib's sense: `𝒜ᵢ • Mⱼ ⊆ Mᵢ₊ⱼ`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance gradedSMul (M : GradedLeftModule.{u, v} 𝒜) : SetLike.GradedSMul 𝒜 M.grading where
  smul_mem _ _ _ _ hr hm := M.smul_mem hr hm

/-- Morphisms `M ⟶ N` of graded modules form an abelian group under pointwise addition: sums,
negatives and integer multiples of degree-preserving maps preserve degrees.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance (M N : GradedLeftModule.{u, v} 𝒜) : AddCommGroup (Hom M N) where
  add f g := ⟨f.hom + g.hom, fun hm => add_mem (f.map_mem hm) (g.map_mem hm)⟩
  zero := ⟨0, fun _ => zero_mem _⟩
  neg f := ⟨-f.hom, fun hm => neg_mem (f.map_mem hm)⟩
  sub f g := ⟨f.hom - g.hom, fun hm => sub_mem (f.map_mem hm) (g.map_mem hm)⟩
  nsmul n f := ⟨n • f.hom, fun hm => nsmul_mem (f.map_mem hm) n⟩
  zsmul n f := ⟨n • f.hom, fun hm => zsmul_mem (f.map_mem hm) n⟩
  add_assoc f g h := Hom.ext (add_assoc f.hom g.hom h.hom)
  zero_add f := Hom.ext (zero_add f.hom)
  add_zero f := Hom.ext (add_zero f.hom)
  nsmul_zero f := Hom.ext (AddMonoid.nsmul_zero f.hom)
  nsmul_succ n f := Hom.ext (AddMonoid.nsmul_succ n f.hom)
  sub_eq_add_neg f g := Hom.ext (sub_eq_add_neg f.hom g.hom)
  zsmul_zero' f := Hom.ext (SubNegMonoid.zsmul_zero' f.hom)
  zsmul_succ' n f := Hom.ext (SubNegMonoid.zsmul_succ' n f.hom)
  zsmul_neg' n f := Hom.ext (SubNegMonoid.zsmul_neg' n f.hom)
  neg_add_cancel f := Hom.ext (neg_add_cancel f.hom)
  add_comm f g := Hom.ext (add_comm f.hom g.hom)

/-- `R-Mod` is preadditive: composition is biadditive.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance preadditive : Preadditive (GradedLeftModule.{u, v} 𝒜) where
  homGroup M N := inferInstanceAs (AddCommGroup (Hom M N))
  add_comp _ _ _ f f' g := Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- Morphisms of graded modules form a `k`-module: `c • f` is `m ↦ c • f m`, the action of the
central element `algebraMap k R c` of degree zero. Scoped (`open GradedLeftModule`): at `k = ℤ`
it agrees with the integer action of the additive group only propositionally.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
scoped instance homModule (M N : GradedLeftModule.{u, v} 𝒜) : Module k (Hom M N) where
  smul c f :=
    ⟨ModuleCat.ofHom
      { toFun := fun m => algebraMap k R c • f.hom.hom m
        map_add' := fun x y => by rw [map_add, smul_add]
        map_smul' := fun r x => by
          rw [map_smul, smul_smul, smul_smul, Algebra.commutes, RingHom.id_apply] },
      fun {i} {_} hm => by
        have h := N.smul_mem (SetLike.algebraMap_mem_graded 𝒜 c) (f.map_mem hm)
        rwa [zero_add] at h⟩
  one_smul f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k R 1 • f.hom.hom m = f.hom.hom m
    rw [map_one, one_smul]
  mul_smul c d f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k R (c * d) • f.hom.hom m =
      algebraMap k R c • algebraMap k R d • f.hom.hom m
    rw [map_mul, mul_smul]
  smul_zero c := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun _ =>
    smul_zero (algebraMap k R c)
  smul_add c f g := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m =>
    smul_add (algebraMap k R c) (f.hom.hom m) (g.hom.hom m)
  add_smul c d f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k R (c + d) • f.hom.hom m =
      algebraMap k R c • f.hom.hom m + algebraMap k R d • f.hom.hom m
    rw [map_add, add_smul]
  zero_smul f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k R 0 • f.hom.hom m = 0
    rw [map_zero, zero_smul]

/-- `R-Mod` is `k`-linear: composition is `k`-bilinear. Scoped (`open GradedLeftModule`), as
`ModuleCat.moduleOfAlgebraModule` is: at `k = ℤ` a global instance would be a second `Linear ℤ`
path beside `CategoryTheory.Linear.preadditiveIntLinear`, not definitionally equal to it.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
scoped instance linear : Linear k (GradedLeftModule.{u, v} 𝒜) where
  homModule M N := inferInstanceAs (Module k (Hom M N))
  smul_comp _ _ _ c f g := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m =>
    map_smul g.hom.hom (algebraMap k R c) (f.hom.hom m)
  comp_smul _ _ _ _ _ _ := rfl

/-- The grading shift `M(n)`: the same module with pieces `M(n)ᵢ = Mᵢ₊ₙ`, and the same maps.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
def shift (n : ℤ) : GradedLeftModule.{u, v} 𝒜 ⥤ GradedLeftModule.{u, v} 𝒜 where
  obj M :=
    { mod := M.mod
      grading := fun i => M.grading (i + n)
      isInternal := by
        have h1 : DirectSum.IsInternal fun i => (M.grading i).toIntSubmodule := M.isInternal
        have h2 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
          fun i => (M.grading i).toIntSubmodule).1 h1
        have h3 : iSupIndep fun i => (M.grading (i + n)).toIntSubmodule :=
          h2.1.comp (add_left_injective n)
        have h4 : ⨆ i, (M.grading (i + n)).toIntSubmodule = ⊤ :=
          ((Equiv.addRight n).iSup_comp (g := fun i => (M.grading i).toIntSubmodule)).trans h2.2
        have h5 : DirectSum.IsInternal fun i => (M.grading (i + n)).toIntSubmodule :=
          (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨h3, h4⟩
        exact h5
      smul_mem := fun {_ _ _ _} hr hm => by
        have h := M.smul_mem hr hm
        rwa [← add_assoc] at h }
  map f := ⟨f.hom, f.map_mem⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The grading shift on `R-Mod`: `M⟦n⟧ = M(n)`, `M⟦n⟧ᵢ = Mᵢ₊ₙ`. The graded Hom
`Hom^•(M, N) = ⨁ᵢ Hom(M, N(i))` has summands `ShiftedHom M N i = (M ⟶ N⟦i⟧)`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance hasShift : HasShift (GradedLeftModule.{u, v} 𝒜) ℤ :=
  have e : ∀ {M N : GradedLeftModule.{u, v} 𝒜} (h : M = N),
      (eqToHom h).hom = eqToHom (congrArg mod h) := by
    rintro _ _ rfl
    rfl
  have c : ∀ {L M N : GradedLeftModule.{u, v} 𝒜} (f : L ⟶ M) (g : M ⟶ N),
      (f ≫ g).hom = f.hom ≫ g.hom := fun _ _ => rfl
  hasShiftMk _ _
    { F := shift
      zero := NatIso.ofComponents
        (fun M =>
          { hom := ⟨𝟙 M.mod, fun {i m} hm => by
              change m ∈ M.grading (i + 0) at hm
              rwa [add_zero] at hm⟩
            inv := ⟨𝟙 M.mod, fun {i m} hm => by
              change m ∈ M.grading (i + 0)
              rwa [add_zero]⟩
            hom_inv_id := Hom.ext (Category.id_comp _)
            inv_hom_id := Hom.ext (Category.id_comp _) })
        fun f => Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      add := fun a b => NatIso.ofComponents
        (fun M =>
          { hom := ⟨𝟙 M.mod, fun {i m} hm => by
              change m ∈ M.grading (i + (a + b)) at hm
              change m ∈ M.grading (i + b + a)
              rwa [add_assoc, add_comm b a]⟩
            inv := ⟨𝟙 M.mod, fun {i m} hm => by
              change m ∈ M.grading (i + b + a) at hm
              change m ∈ M.grading (i + (a + b))
              rwa [add_comm a b, ← add_assoc]⟩
            hom_inv_id := Hom.ext (Category.id_comp _)
            inv_hom_id := Hom.ext (Category.id_comp _) })
        fun f => Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      assoc_hom_app := fun _ _ _ _ => Hom.ext <| by
        simp only [c, e]
        rfl
      zero_add_hom_app := fun _ _ => Hom.ext <| by
        simp only [c, e]
        rfl
      add_zero_hom_app := fun _ _ => Hom.ext <| by
        simp only [c, e]
        rfl }

end GradedLeftModule
namespace GradedBimodule

open TensorProduct

variable {𝒜 : ℤ → Submodule k R} [GradedAlgebra 𝒜]

/-- Morphisms `M ⟶ N` of graded bimodules form an abelian group under pointwise addition: sums,
negatives and integer multiples of degree-preserving maps preserve degrees.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance (M N : GradedBimodule.{u, v} 𝒜) : AddCommGroup (Hom M N) where
  add f g := ⟨f.hom + g.hom, fun hm => add_mem (f.map_mem hm) (g.map_mem hm)⟩
  zero := ⟨0, fun _ => zero_mem _⟩
  neg f := ⟨-f.hom, fun hm => neg_mem (f.map_mem hm)⟩
  sub f g := ⟨f.hom - g.hom, fun hm => sub_mem (f.map_mem hm) (g.map_mem hm)⟩
  nsmul n f := ⟨n • f.hom, fun hm => nsmul_mem (f.map_mem hm) n⟩
  zsmul n f := ⟨n • f.hom, fun hm => zsmul_mem (f.map_mem hm) n⟩
  add_assoc f g h := Hom.ext (add_assoc f.hom g.hom h.hom)
  zero_add f := Hom.ext (zero_add f.hom)
  add_zero f := Hom.ext (add_zero f.hom)
  nsmul_zero f := Hom.ext (AddMonoid.nsmul_zero f.hom)
  nsmul_succ n f := Hom.ext (AddMonoid.nsmul_succ n f.hom)
  sub_eq_add_neg f g := Hom.ext (sub_eq_add_neg f.hom g.hom)
  zsmul_zero' f := Hom.ext (SubNegMonoid.zsmul_zero' f.hom)
  zsmul_succ' n f := Hom.ext (SubNegMonoid.zsmul_succ' n f.hom)
  zsmul_neg' n f := Hom.ext (SubNegMonoid.zsmul_neg' n f.hom)
  neg_add_cancel f := Hom.ext (neg_add_cancel f.hom)
  add_comm f g := Hom.ext (add_comm f.hom g.hom)

/-- `R-Bim` is preadditive: composition is biadditive.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance preadditive : Preadditive (GradedBimodule.{u, v} 𝒜) where
  homGroup M N := inferInstanceAs (AddCommGroup (Hom M N))
  add_comp _ _ _ f f' g := Hom.ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := Hom.ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

/-- Morphisms of graded bimodules form a `k`-module: `c • f` is `m ↦ c • f m`, the action of the
central element `algebraMap k (R ⊗[k] Rᵐᵒᵖ) c = c ⊗ 1` of degree zero. Scoped
(`open GradedBimodule`): at `k = ℤ` it agrees with the integer action only propositionally.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
scoped instance homModule (M N : GradedBimodule.{u, v} 𝒜) : Module k (Hom M N) where
  smul c f :=
    ⟨ModuleCat.ofHom
      { toFun := fun m => algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • f.hom.hom m
        map_add' := fun x y => by rw [map_add, smul_add]
        map_smul' := fun r x => by
          rw [map_smul, smul_smul, smul_smul, Algebra.commutes, RingHom.id_apply] },
      fun {i} {_} hm => by
        have h := N.isGrading.left_mem (SetLike.algebraMap_mem_graded 𝒜 c) (f.map_mem hm)
        rwa [zero_add, ← Algebra.TensorProduct.algebraMap_apply] at h⟩
  one_smul f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k (R ⊗[k] Rᵐᵒᵖ) 1 • f.hom.hom m = f.hom.hom m
    rw [map_one, one_smul]
  mul_smul c d f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k (R ⊗[k] Rᵐᵒᵖ) (c * d) • f.hom.hom m =
      algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • algebraMap k (R ⊗[k] Rᵐᵒᵖ) d • f.hom.hom m
    rw [map_mul, mul_smul]
  smul_zero c := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun _ =>
    smul_zero (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c)
  smul_add c f g := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m =>
    smul_add (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c) (f.hom.hom m) (g.hom.hom m)
  add_smul c d f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k (R ⊗[k] Rᵐᵒᵖ) (c + d) • f.hom.hom m =
      algebraMap k (R ⊗[k] Rᵐᵒᵖ) c • f.hom.hom m + algebraMap k (R ⊗[k] Rᵐᵒᵖ) d • f.hom.hom m
    rw [map_add, add_smul]
  zero_smul f := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m => by
    change algebraMap k (R ⊗[k] Rᵐᵒᵖ) 0 • f.hom.hom m = 0
    rw [map_zero]
    exact zero_smul (R ⊗[k] Rᵐᵒᵖ) (f.hom.hom m)

/-- `R-Bim` is `k`-linear: composition is `k`-bilinear. Scoped (`open GradedBimodule`), as
`ModuleCat.moduleOfAlgebraModule` is: at `k = ℤ` a global instance would be a second `Linear ℤ`
path beside `CategoryTheory.Linear.preadditiveIntLinear`, not definitionally equal to it.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
scoped instance linear : Linear k (GradedBimodule.{u, v} 𝒜) where
  homModule M N := inferInstanceAs (Module k (Hom M N))
  smul_comp _ _ _ c f g := Hom.ext <| ModuleCat.hom_ext <| LinearMap.ext fun m =>
    map_smul g.hom.hom (algebraMap k (R ⊗[k] Rᵐᵒᵖ) c) (f.hom.hom m)
  comp_smul _ _ _ _ _ _ := rfl

/-- The grading shift `M(n)`: the same bimodule with pieces `M(n)ᵢ = Mᵢ₊ₙ`, and the same maps.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
def shift (n : ℤ) : GradedBimodule.{u, v} 𝒜 ⥤ GradedBimodule.{u, v} 𝒜 where
  obj M :=
    { bimod := M.bimod
      grading := fun i => M.grading (i + n)
      isGrading :=
        { isInternal := by
            have h1 : DirectSum.IsInternal fun i => (M.grading i).toIntSubmodule :=
              M.isGrading.isInternal
            have h2 := (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top
              fun i => (M.grading i).toIntSubmodule).1 h1
            have h3 : iSupIndep fun i => (M.grading (i + n)).toIntSubmodule :=
              h2.1.comp (add_left_injective n)
            have h4 : ⨆ i, (M.grading (i + n)).toIntSubmodule = ⊤ :=
              ((Equiv.addRight n).iSup_comp
                (g := fun i => (M.grading i).toIntSubmodule)).trans h2.2
            have h5 : DirectSum.IsInternal fun i => (M.grading (i + n)).toIntSubmodule :=
              (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2 ⟨h3, h4⟩
            exact h5
          left_mem := fun {_ _ _ _} hr hm => by
            have h := M.isGrading.left_mem hr hm
            rwa [← add_assoc] at h
          right_mem := fun {_ _ _ _} hr hm => by
            have h := M.isGrading.right_mem hr hm
            rwa [add_right_comm] at h } }
  map f := ⟨f.hom, f.map_mem⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The grading shift on `R-Bim`: `M⟦n⟧ = M(n)`, `M⟦n⟧ᵢ = Mᵢ₊ₙ`. The graded Hom
`Hom^•(M, N) = ⨁ᵢ Hom(M, N(i))` has summands `ShiftedHom M N i = (M ⟶ N⟦i⟧)`.
See more: Elias–Williamson, *Soergel calculus*, p. 21, prose (end of §3.1).
Catalogue: rt-con-polynomial-ring-r-h-graded-categories-r-mod-r-bim. -/
instance hasShift : HasShift (GradedBimodule.{u, v} 𝒜) ℤ :=
  have e : ∀ {M N : GradedBimodule.{u, v} 𝒜} (h : M = N),
      (eqToHom h).hom = eqToHom (congrArg bimod h) := by
    rintro _ _ rfl
    rfl
  have c : ∀ {L M N : GradedBimodule.{u, v} 𝒜} (f : L ⟶ M) (g : M ⟶ N),
      (f ≫ g).hom = f.hom ≫ g.hom := fun _ _ => rfl
  hasShiftMk _ _
    { F := shift
      zero := NatIso.ofComponents
        (fun M =>
          { hom := ⟨𝟙 M.bimod, fun {i m} hm => by
              change m ∈ M.grading (i + 0) at hm
              rwa [add_zero] at hm⟩
            inv := ⟨𝟙 M.bimod, fun {i m} hm => by
              change m ∈ M.grading (i + 0)
              rwa [add_zero]⟩
            hom_inv_id := Hom.ext (Category.id_comp _)
            inv_hom_id := Hom.ext (Category.id_comp _) })
        fun f => Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      add := fun a b => NatIso.ofComponents
        (fun M =>
          { hom := ⟨𝟙 M.bimod, fun {i m} hm => by
              change m ∈ M.grading (i + (a + b)) at hm
              change m ∈ M.grading (i + b + a)
              rwa [add_assoc, add_comm b a]⟩
            inv := ⟨𝟙 M.bimod, fun {i m} hm => by
              change m ∈ M.grading (i + b + a) at hm
              change m ∈ M.grading (i + (a + b))
              rwa [add_comm a b, ← add_assoc]⟩
            hom_inv_id := Hom.ext (Category.id_comp _)
            inv_hom_id := Hom.ext (Category.id_comp _) })
        fun f => Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      assoc_hom_app := fun _ _ _ _ => Hom.ext <| by
        simp only [c, e]
        rfl
      zero_add_hom_app := fun _ _ => Hom.ext <| by
        simp only [c, e]
        rfl
      add_zero_hom_app := fun _ _ => Hom.ext <| by
        simp only [c, e]
        rfl }

end GradedBimodule

