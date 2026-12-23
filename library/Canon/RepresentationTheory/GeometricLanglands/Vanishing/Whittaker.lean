import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Averaging
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.QTowerLocal
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.LinearAlgebra.Dual.Defs

noncomputable section

universe w v u

open CategoryTheory

namespace AlgebraicGeometry.Drinfeld

open Laumon

variable {X S : Scheme.{u}} {p : X ⟶ S} {T : Over S} {L : ℕ → (family p T).Modules} {n : ℕ}

/-- `Q_k → Q_j` for `j ≤ k`, `(E, κ_1^*, …, κ_k^*) ↦ (E, κ_1^*, …, κ_j^*)`; at `j = 1`, `k = n`
FGV's `ν : Q → Bun'_n`, `(M, (s_i)) ↦ (M, s_1 : Ω^{n-1} → M)`.
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
def PluckerData.restrict {j k : ℕ} (h : j ≤ k) : PluckerData p T L n k ⥤ PluckerData p T L n j where
  obj q := ⟨q.dual, q.dual_rank, fun i hi hj ↦ q.kappa i hi (hj.trans h),
    fun i hi hj ↦ q.nonzero i hi (hj.trans h), fun V hV ↦ by
      intro a b hb hba ha m hm hm0 v w
      exact q.plucker V hV a b hb hba (ha.trans h) m hm hm0 v w⟩
  map {x y} f := ⟨PluckerData.Hom.iso (q := x) (q' := y) f,
    fun i hi hj ↦ PluckerData.Hom.comm (q := x) (q' := y) f i hi (hj.trans h)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

end AlgebraicGeometry.Drinfeld

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] (F : ShriekSheafFormalism.{w} C)

/-- FGV's `W_E` on `Q`: an object of `D(Q)` whose restriction `ι_d^*` to each component
`ι_d : Q^d → Q` (the degree-`d` component of `Q = ⊔_d Q^d`) is identified with `W^d_E`
(`W^d_E = 'H^d_{n,E}(Ψ^0)`, `averagingFunctorQ`).
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
structure WhittakerSheaf {Q : C} {Qd : ℕ → C} (ι : ∀ d, Qd d ⟶ Q) (W : ∀ d, F.D (Qd d)) where
  /-- `W_E ∈ D(Q)`. -/ obj : F.D Q
  /-- `W_E|_{Q^d} ≅ W^d_E`. -/ restrictIso (d : ℕ) : (F.pull (ι d)).obj obj ≅ W d

variable {F}

/-- `Aut'_E := ν_!(W_E)` on `Bun'_n`, for `ν : Q → Bun'_n`.
See more: fgv-whittaker-patterns, p. 16, unnumbered.
Catalogue: rt-con-sheaf-w-e-q-morphism-aut-e. -/
def autPrime {Q Bun : C} {Qd : ℕ → C} {ι : ∀ d, Qd d ⟶ Q} {W : ∀ d, F.D (Qd d)}
    (ν : Q ⟶ Bun) (WE : WhittakerSheaf F ι W) : F.D Bun :=
  (F.pushShriek ν).obj WE.obj

end AlgebraicGeometry.Laumon

namespace Submodule

variable {k O V Q : Type*} [CommRing k] [CommRing O] [Algebra k O]
  [AddCommGroup V] [Module O V] [Module k V] [IsScalarTower k O V]
  [AddCommGroup Q] [Module O Q] [Module k Q] [IsScalarTower k O Q]

/-- The twists `Λ(i·y) = {v | t^i v ∈ Λ}` (`= t^{-i}Λ` when `V = Λ ⊗ K_y`), `t` a uniformiser at
`y`, increasing in `i`.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
def twist (Λ : Submodule O V) (t : O) : ℕ →o Submodule O V where
  toFun i := Λ.comap (t ^ i • LinearMap.id)
  monotone' i i' h v hv := by
    simp only [mem_comap, LinearMap.smul_apply, LinearMap.id_apply] at hv ⊢
    rw [← Nat.add_sub_cancel' h, pow_add, mul_comm, mul_smul]
    exact Λ.smul_mem _ hv

variable (Q) in
/-- The fibre `Hom_{D_y}(Q, Λ(i·y)) / Hom_{D_y}(Q, Λ)` of `E^i_k = 'H^i_{N_k,y}` over a point of
`Q_k^y` (`Q = M/M_k`, `Λ = M_k`), as a `k`-module.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
abbrev TwistHomQuotient (Λ : Submodule O V) (t : O) (i : ℕ) : Type _ :=
  (Q →ₗ[O] Λ.twist t i) ⧸
    LinearMap.range (LinearMap.compRight (M := Q) O
      (Submodule.inclusion fun v (hv : v ∈ Λ) ↦ Λ.smul_mem _ hv : Λ →ₗ[O] Λ.twist t i))

/-- The inclusion `E^i_k ↪ E^{i'}_k`, `i ≤ i'`, induced by `Λ(i·y) ⊆ Λ(i'·y)`.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
def TwistHomQuotient.map (Λ : Submodule O V) (t : O) {i i' : ℕ} (h : i ≤ i') :
    TwistHomQuotient Q Λ t i →ₗ[k] TwistHomQuotient Q Λ t i' :=
  (Submodule.mapQ _ _ (LinearMap.compRight (M := Q) O
    (Submodule.inclusion ((Λ.twist t).monotone h)))
    (by rintro _ ⟨f, rfl⟩; exact ⟨f, LinearMap.ext fun _ ↦ rfl⟩)).restrictScalars k

/-- `pr_{i',i} : Ě^{i'}_k → Ě^i_k` (`i ≤ i'`), `Ě^i_k = Module.Dual k E^i_k` the dual fibre:
the transpose of `E^i_k ↪ E^{i'}_k`.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-con-tower-vector-bundles-e-i-k-q-k-y-dual-i-k. -/
def TwistHomQuotient.dualProj (Λ : Submodule O V) (t : O) {i i' : ℕ} (h : i ≤ i') :
    Module.Dual k (TwistHomQuotient Q Λ t i') →ₗ[k] Module.Dual k (TwistHomQuotient Q Λ t i) :=
  Module.Dual.transpose (TwistHomQuotient.map Λ t h)

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- The flag `0 = M_0 ⊂ M_1 ⊂ ⋯ ⊂ M_k ⊂ M` of a point of `Q_k^y`: `F_i` for `1 ≤ i ≤ k`, `0` at
`i = 0` and `M` beyond `k`.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
def truncFlag (F : ℕ →o Submodule A M) (k : ℕ) : ℕ →o Submodule A M where
  toFun i := if i = 0 then ⊥ else if i ≤ k then F i else ⊤
  monotone' i j hij := by
    dsimp only
    split_ifs <;> first | exact bot_le | exact le_top | exact F.monotone hij | omega

end Submodule

namespace LinearEquiv

variable {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]

/-- `N_{k,D}`: the automorphisms strictly upper-triangular for `0 = M_0 ⊂ ⋯ ⊂ M_k ⊂ M`, i.e.
`g` and `g⁻¹` move each step only by the previous one.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
def flagUnipotent (F : ℕ →o Submodule A M) (k : ℕ) : Subgroup (M ≃ₗ[A] M) where
  carrier := {g | ∀ i, ∀ m ∈ Submodule.truncFlag F k (i + 1),
    g m - m ∈ Submodule.truncFlag F k i ∧ g.symm m - m ∈ Submodule.truncFlag F k i}
  one_mem' {i m} _ := by
    show m - m ∈ _ ∧ m - m ∈ _
    simp only [sub_self, Submodule.zero_mem, and_self]
  mul_mem' {g h} hg hh i m hm := by
    set G := Submodule.truncFlag F k
    have up : ∀ y ∈ G (i + 1), ∀ z, z - y ∈ G i → z ∈ G (i + 1) := fun y hy z hz ↦ by
      simpa only [sub_add_cancel] using (G (i + 1)).add_mem (G.monotone (Nat.le_succ i) hz) hy
    refine ⟨?_, ?_⟩
    · show g (h m) - m ∈ G i
      simpa only [sub_add_sub_cancel] using
        (G i).add_mem (hg i _ (up m hm _ (hh i m hm).1)).1 (hh i m hm).1
    · show h.symm (g.symm m) - m ∈ G i
      simpa only [sub_add_sub_cancel] using
        (G i).add_mem (hh i _ (up m hm _ (hg i m hm).2)).2 (hg i m hm).2
  inv_mem' {g} hg i m hm := ⟨(hg i m hm).2, (hg i m hm).1⟩

/-- `'N_{k,D} ⊆ N_{k,D}`: the elements inducing the identity on `M_k`.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
def flagUnipotentSub (F : ℕ →o Submodule A M) (k : ℕ) : Subgroup (M ≃ₗ[A] M) :=
  flagUnipotent F k ⊓ fixingSubgroup (M ≃ₗ[A] M) (Submodule.truncFlag F k k : Set M)

/-- `''N_{k,D} ⊆ N_{k,D}`: the elements inducing the identity on `M/M_{k-1}`.
See more: gaitsgory-vanishing-conjecture, §5.4, unnumbered (p. 32, prose).
Catalogue: rt-def-subgroups-n-k-d-n-k-d-unipotent-group-n-k-d-associated-group. -/
def flagUnipotentQuot (F : ℕ →o Submodule A M) (k : ℕ) : Subgroup (M ≃ₗ[A] M) where
  carrier := {g | g ∈ flagUnipotent F k ∧ ∀ m, g m - m ∈ Submodule.truncFlag F k (k - 1)}
  one_mem' := ⟨one_mem _, fun m ↦ by simp only [coe_one, id_eq, sub_self, Submodule.zero_mem]⟩
  mul_mem' {g h} hg hh := ⟨mul_mem hg.1 hh.1, fun m ↦ by
    simpa only [mul_apply, sub_add_sub_cancel] using
      Submodule.add_mem _ (hg.2 (h m)) (hh.2 m)⟩
  inv_mem' {g} hg := ⟨inv_mem hg.1, fun m ↦ by
    simpa only [coe_inv, apply_symm_apply, neg_sub] using Submodule.neg_mem _ (hg.2 (g.symm m))⟩

end LinearEquiv
