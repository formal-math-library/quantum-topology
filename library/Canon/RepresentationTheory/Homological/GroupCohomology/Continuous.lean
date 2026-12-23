import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.RepresentationTheory.Homological.GroupCohomology.Functoriality
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology
import Mathlib.Topology.ContinuousMap.Algebra

universe u

open CategoryTheory

namespace ContinuousCohomology

variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [TopologicalSpace A] [IsTopologicalAddGroup A] [ContinuousConstSMul k A]
  (hA : Continuous fun p : G × A => A.ρ p.1 p.2)

include hA in
/-- The *continuous cochain complex* `C^•_cont(G, M)` of a topological `G`-module `M`:
`C^n_cont(G, M)` is the `k`-module of continuous maps `Gⁿ → M` (for `n = 0` the maps from a point,
i.e. `M`), with the inhomogeneous differential
`(dⁿ f)(g₁, …, g_{n+1}) = g₁ f(g₂, …, g_{n+1}) + Σ_{i=1}^{n} (-1)^i f(…, g_i g_{i+1}, …)
  + (-1)^{n+1} f(g₁, …, g_n)`, i.e. Mathlib's `inhomogeneousCochains.d` restricted to continuous
cochains; joint continuity of the action is what makes `dⁿ` preserve continuity.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.98 (continued),
p. 205.
Catalogue: nt-con-continuous-cochain-complex. -/
noncomputable def inhomogeneousCochains : CochainComplex (ModuleCat k) ℕ :=
  CochainComplex.of (fun n => ModuleCat.of k C(Fin n → G, A))
    (fun n => ModuleCat.ofHom
      { toFun := fun f => ⟨(_root_.inhomogeneousCochains.d A n).hom f, by
          have hsum : ∀ j : Fin (n + 1), Continuous fun g : Fin (n + 1) → G =>
              (-1 : k) ^ ((j : ℕ) + 1) • f (Fin.contractNth j (· * ·) g) := fun j => by
            have hc : Continuous fun g : Fin (n + 1) → G => f (Fin.contractNth j (· * ·) g) :=
              f.continuous.comp (continuous_pi fun i => by
                unfold Fin.contractNth; split_ifs <;> fun_prop)
            rcases neg_one_pow_eq_or k ((j : ℕ) + 1) with h | h <;>
              simp only [h, one_smul, neg_one_smul] <;> first | exact hc | exact hc.neg
          exact ((hA.comp ((continuous_apply 0).prodMk (f.continuous.comp
            (continuous_pi fun i => continuous_apply i.succ)))).add
            (continuous_finsetSum _ fun j _ => hsum j)).congr
            fun g => by rw [_root_.inhomogeneousCochains.d_hom_apply]; rfl⟩
        map_add' := fun f g => by
          ext
          simp only [ContinuousMap.coe_add, map_add, ContinuousMap.coe_mk, Pi.add_apply,
            ContinuousMap.add_apply]
        map_smul' := fun r f => by
          ext
          simp only [ContinuousMap.coe_smul, map_smul, ContinuousMap.coe_mk, Pi.smul_apply,
            RingHom.id_apply] })
    fun n => by
      ext f : 2
      refine ContinuousMap.ext fun x => ?_
      have h := congr_fun (congr($((groupCohomology.inhomogeneousCochains A).d_comp_d n (n + 1)
        (n + 1 + 1)).hom ⇑(f : C(Fin n → G, A)))) x
      simp only [CochainComplex.of_d, ModuleCat.hom_comp, LinearMap.comp_apply] at h ⊢
      exact h

/-- The *continuous `n`-cocycles* `Zⁿ_cont(G, M) = Ker dⁿ ⊆ Cⁿ_cont(G, M)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.99, p. 206.
Catalogue: nt-def-continuous-group-cohomology-2. -/
noncomputable def inhomogeneousCocycles (n : ℕ) : Submodule k C(Fin n → G, A) :=
  LinearMap.ker ((inhomogeneousCochains A hA).d n (n + 1)).hom

/-- The *continuous `n`-coboundaries* `Bⁿ_cont(G, M) = Im d^{n-1} ⊆ Cⁿ_cont(G, M)`; `B⁰ = 0`
(the differential into degree `0` of a complex indexed by `ℕ` is zero).

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.99, p. 206.
Catalogue: nt-def-continuous-group-cohomology-2. -/
noncomputable def inhomogeneousCoboundaries (n : ℕ) : Submodule k C(Fin n → G, A) :=
  LinearMap.range ((inhomogeneousCochains A hA).d (n - 1) n).hom

/-- The *`n`-th continuous cohomology group* `Hⁿ_cont(G, M) = Zⁿ_cont / Bⁿ_cont`, the `n`-th
cohomology of the continuous cochain complex `C^•_cont(G, M)`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.99, p. 206.
Catalogue: nt-def-continuous-group-cohomology-2. -/
noncomputable def inhomogeneousCohomology (n : ℕ) : ModuleCat k :=
  (inhomogeneousCochains A hA).homology n

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {B : Rep.{u} k H} [TopologicalSpace B] [IsTopologicalAddGroup B] [ContinuousConstSMul k B]
  (hB : Continuous fun p : H × B => B.ρ p.1 p.2)

/-- The cochain map `C^•_cont(H, N) ⟶ C^•_cont(G, M)`, `x ↦ (g ↦ φ (x (f ∘ g)))`, induced by a
continuous homomorphism `f : G → H` and a continuous `G`-map `φ : N → M`: the continuous
restriction of Mathlib's `groupCohomology.cochainsMap`, from which restriction (`f` the inclusion
of a subgroup) and inflation (`f` the projection to a quotient) are built.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered,
paragraph before Proposition A.107, p. 209.
Catalogue: nt-con-restriction-map. -/
noncomputable def inhomogeneousCochainsMap (f : G →ₜ* H) (φ : Rep.res f.toMonoidHom B ⟶ A)
    (hφ : Continuous (φ.hom : B → A)) :
    inhomogeneousCochains B hB ⟶ inhomogeneousCochains A hA where
  f i := ModuleCat.ofHom
    { toFun := fun x => ⟨fun g => φ.hom (x (f ∘ g)), hφ.comp (x.continuous.comp
        (continuous_pi fun j => (map_continuous f).comp (continuous_apply j)))⟩
      map_add' := fun x y => by ext; exact φ.hom.toLinearMap.map_add _ _
      map_smul' := fun r x => by ext; exact φ.hom.toLinearMap.map_smul r _ }
  comm' i j (hij : i + 1 = j) := by
    subst hij
    ext x : 2
    refine ContinuousMap.ext fun g => ?_
    change C(Fin i → H, B) at x
    have h := congr_fun (congr($((groupCohomology.cochainsMap f.toMonoidHom φ).comm i
      (i + 1)).hom ⇑x)) g
    simp only [inhomogeneousCochains, CochainComplex.of_d, ModuleCat.hom_comp, ModuleCat.hom_ofHom,
      LinearMap.comp_apply] at h ⊢
    exact h

/-- The *restriction map* `res : Hⁿ_cont(G, M) → Hⁿ_cont(S, M)` to a subgroup `S ≤ G`, induced by
restricting a continuous cocycle on `Gⁿ` to `Sⁿ`. The source takes `S` closed normal and `n = 1`;
neither is needed to define it.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered,
paragraph before Proposition A.107, p. 209.
Catalogue: nt-con-restriction-map. -/
noncomputable def restriction (S : Subgroup G) (n : ℕ) :
    inhomogeneousCohomology A hA n ⟶ inhomogeneousCohomology (Rep.res S.subtype A)
      (by exact hA.comp (continuous_subtype_val.prodMap continuous_id)) n :=
  HomologicalComplex.homologyMap (inhomogeneousCochainsMap (Rep.res S.subtype A) _ hA
    ⟨S.subtype, continuous_subtype_val⟩ (𝟙 _) continuous_id) n

/-- The *inflation map* `Inf : Hⁿ_cont(G/S, M^S) → Hⁿ_cont(G, M)` for a normal subgroup `S ≤ G`:
a continuous cocycle `a` on `(G/S)ⁿ` with values in `M^S` goes to `ā(g) = a(g S) ∈ M^S ⊆ M`.
`M^S` carries the subspace topology, and the action of `G/S` on it is continuous because
`G × M^S → G/S × M^S` is an open quotient map. The source takes `S` closed and `n = 1`.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, §A.5.2, unnumbered,
paragraph before Proposition A.107, p. 209.
Catalogue: nt-con-inflation-map. -/
noncomputable def inflation (S : Subgroup G) [S.Normal] (n : ℕ) :
    letI : ContinuousConstSMul k (A.quotientToInvariants S) := ⟨fun c => by
      refine continuous_induced_rng.2 ?_
      show Continuous fun x : A.quotientToInvariants S => c • (x : A)
      exact (continuous_const_smul c).comp continuous_subtype_val⟩
    inhomogeneousCohomology (A.quotientToInvariants S) (by
      refine ((QuotientGroup.isOpenQuotientMap_mk (N := S)).prodMap
        IsOpenQuotientMap.id).continuous_comp_iff.1 (continuous_induced_rng.2 ?_)
      show Continuous fun p : G × Representation.invariants (A.ρ.comp S.subtype) =>
        A.ρ p.1 (p.2 : A)
      exact hA.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))) n ⟶
      inhomogeneousCohomology A hA n :=
  letI : ContinuousConstSMul k (A.quotientToInvariants S) := ⟨fun c => by
    refine continuous_induced_rng.2 ?_
    show Continuous fun x : A.quotientToInvariants S => c • (x : A)
    exact (continuous_const_smul c).comp continuous_subtype_val⟩
  HomologicalComplex.homologyMap (inhomogeneousCochainsMap A hA _ ⟨QuotientGroup.mk' S,
    QuotientGroup.continuous_mk⟩ (Rep.ofHom (A.ρ.quotientToInvariants_lift S))
    continuous_subtype_val) n

end ContinuousCohomology

namespace ContinuousCohomology

/-- `H¹_cont(G, M)` is *trivial* (a one-element pointed set) for a group `M` on which `G` acts by
automorphisms: every continuous 1-cocycle `a : G → M`, `a(g h) = a(g) · g(a(h))` (Serre's
convention), is cohomologous to the trivial one, `a(g) = α⁻¹ · g(α)` for some `α ∈ M`. Stated
without forming the quotient set; topological-group axioms on `G`,
`M` and continuity of the action are standing assumptions of the source not needed to state it.

See more: Fontaine–Ouyang, Theory of p-adic Galois representations, Definition A.105, p. 207.
Catalogue: nt-def-triviality-of-h-1. -/
def IsTrivialH1 (G M : Type*) [Group G] [TopologicalSpace G] [Group M] [TopologicalSpace M]
    [MulDistribMulAction G M] : Prop :=
  ∀ a : G → M, Continuous a → (∀ g h : G, a (g * h) = a g * g • a h) →
    ∃ α : M, ∀ g : G, a g = α⁻¹ * g • α

end ContinuousCohomology

/-- The category `Rep(Γ)` of *`p`-adic representations* of a topological group `Γ` (the source
takes `Γ = G_K = Gal(K̄/K)`): finite-dimensional `ℚ_p`-vector spaces `V` with a `ℚ_p`-linear action
of `Γ` that is continuous `Γ × V → V` for the canonical (module) topology on `V`; morphisms are the
`ℚ_p`-linear `Γ`-equivariant maps (a full subcategory of `Rep ℚ_[p] Γ`).

See more: Fontaine, *Représentations p-adiques semi-stables*, §0.1, unnumbered, p. 113.
Catalogue: nt-def-p-adic-representation-of-a-galois-group. -/
abbrev PadicRep (p : ℕ) [Fact p.Prime] (Γ : Type u) [Group Γ] [TopologicalSpace Γ] :=
  ObjectProperty.FullSubcategory fun V : Rep.{u} ℚ_[p] Γ =>
    FiniteDimensional ℚ_[p] V ∧
      letI := moduleTopology ℚ_[p] V
      Continuous fun x : Γ × V => V.ρ x.1 x.2
