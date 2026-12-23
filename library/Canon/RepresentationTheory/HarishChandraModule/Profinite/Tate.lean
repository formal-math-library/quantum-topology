import Canon.RepresentationTheory.HarishChandraModule.Profinite

namespace LieAlgebra

variable (k h : Type*) [Field k] [LieRing h] [LieAlgebra k h]

/-- A Tate Harish-Chandra datum `(H₀, h)` with `h₀ = Lie H₀ ⊆ h` open: a Harish-Chandra pair
`(h, H₀)` with its subalgebra `h₀`, and normal subgroups `H_i` of `H₀`, decreasing, with Lie
algebras `h_i ⊆ h₀`, such that
* every regular function on `H₀` comes from some `H₀/H_i`, so `H₀ = lim H₀/H_i`;
* with the `h_i` as a basis of neighbourhoods of `0`, the Lie algebra `h` is a Tate Lie algebra and
  `h₀` is profinite-dimensional: `h₀/h_i` is finite-dimensional, `h` is complete and its bracket is
  continuous.
See more: Raskin, W-algebras and Whittaker categories, §A.35 and §A.37, unnumbered, pdf pp. 82–83.
Catalogue: rt-con-restricting-filtered-action-h0-arbitrary-subgroup-k. -/
structure TateHarishChandraDatum (H₀ ι : Type*) [Group H₀] [Preorder ι] [IsDirected ι (· ≤ ·)]
    [Nonempty ι] where
  /-- The Harish-Chandra pair `(h, H₀)`; its `lieAlgebra` is `h₀`. -/
  pair : HarishChandraPair k h H₀
  /-- The subgroup `H_i`. -/
  subgroup : ι → Subgroup H₀
  /-- `H_i` is normal in `H₀`. -/
  normal : ∀ i, (subgroup i).Normal
  /-- `i ≤ j` means `H_j ⊆ H_i`. -/
  antitone : Antitone subgroup
  /-- Every regular function on `H₀` comes from some `H₀/H_i`. -/
  exists_forall_mul_eq : ∀ f ∈ pair.regular.toSubalgebra,
    ∃ i, ∀ κ ∈ subgroup i, ∀ x, f (x * κ) = f x
  /-- `h₀/h_i` is finite-dimensional. -/
  finiteCodim : ∀ i, FiniteDimensional k (pair.lieAlgebra.toSubmodule ⧸
    (ComplementaryLemmas.HarishChandraPair.ofSubgroup pair (subgroup i)).lieAlgebra.toSubmodule.comap
      pair.lieAlgebra.toSubmodule.subtype)
  /-- Complete: a compatible family of classes `f i mod h_i` is the image of some `x ∈ h`. -/
  complete : ∀ f : ι → h, (∀ i j, i ≤ j →
      f j - f i ∈ (ComplementaryLemmas.HarishChandraPair.ofSubgroup pair (subgroup i)).lieAlgebra) →
    ∃ x, ∀ i, x - f i ∈ (ComplementaryLemmas.HarishChandraPair.ofSubgroup pair (subgroup i)).lieAlgebra
  /-- The bracket is continuous: `⁅x, h_j⁆ ⊆ h_i` for `j` large. -/
  exists_lie_mem : ∀ (x : h) i, ∃ j,
    ∀ y ∈ (ComplementaryLemmas.HarishChandraPair.ofSubgroup pair (subgroup j)).lieAlgebra,
      ⁅x, y⁆ ∈ (ComplementaryLemmas.HarishChandraPair.ofSubgroup pair (subgroup i)).lieAlgebra

namespace TateHarishChandraDatum

variable {k h} {H₀ ι : Type*} [Group H₀] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  (D : TateHarishChandraDatum k h H₀ ι)

/-- The Lie algebra `h_i ⊆ h₀` of `H_i`. -/
noncomputable def ideal (i : ι) : LieSubalgebra k h :=
  (ComplementaryLemmas.HarishChandraPair.ofSubgroup D.pair (D.subgroup i)).lieAlgebra

variable (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- An object of `Fil C^{K₀} := colim_i Fil C^{H_i K₀}` for `C = h-mod`, `h` a Tate Lie algebra with
its PBW filtration, `H₀` acting by `Ad`, `K₀ ≤ H₀` any subgroup (possibly trivial).
See more: Raskin, W-algebras and Whittaker categories, §A.37, unnumbered, pdf p. 83.
Catalogue: rt-con-restricting-filtered-action-h0-arbitrary-subgroup-k. -/
structure RestrictedFilteredModule (K₀ : Subgroup H₀)
    extends ComplementaryLemmas.RestrictedModule D.pair D.subgroup K₀ V where
  /-- `V` is discrete: every vector is killed by some `h_i`. -/
  discrete : ∀ v : V, ∃ i, ∀ x ∈ D.ideal i, ⁅x, v⁆ = 0

end TateHarishChandraDatum

namespace ProfiniteHarishChandraDatum

variable {k h} {K ι : Type*} [Group K] [Preorder ι] [IsDirected ι (· ≤ ·)] [Nonempty ι]
  (D : ProfiniteHarishChandraDatum k h K ι)

/-- The Tate datum of a profinite datum whose `𝔨` is open in `h` (`h_{i₀} ⊆ 𝔨` for some `i₀`): the
same pair and subgroups, with `h₀ = 𝔨` and the subalgebras `h_i ∩ 𝔨`. A profinite datum with `𝔨`
not open is outside §A.37 and has none. Not in the source.
See more: Raskin, W-algebras and Whittaker categories, §A.35 and §A.37, unnumbered, pdf pp. 82–83.
Catalogue: rt-con-restricting-filtered-action-h0-arbitrary-subgroup-k. -/
def toTate (hopen : ∃ i₀, (D.profinite.ideal i₀ : LieSubalgebra k h) ≤ D.pair.lieAlgebra) :
    TateHarishChandraDatum k h K ι where
  pair := D.pair
  subgroup := D.subgroup
  normal := D.normal
  antitone := D.antitone
  exists_forall_mul_eq := D.exists_forall_mul_eq
  finiteCodim i := by
    let f : D.pair.lieAlgebra.toSubmodule →ₗ[k] h ⧸ (D.profinite.ideal i : Submodule k h) :=
      (D.profinite.ideal i : Submodule k h).mkQ ∘ₗ D.pair.lieAlgebra.toSubmodule.subtype
    have hf : LinearMap.ker f = (ComplementaryLemmas.HarishChandraPair.ofSubgroup D.pair
        (D.subgroup i)).lieAlgebra.toSubmodule.comap D.pair.lieAlgebra.toSubmodule.subtype := by
      ext x
      rw [D.lieAlgebra_subgroup, LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      exact ⟨fun hx => ⟨x.2, hx⟩, fun hx => hx.2⟩
    have := D.profinite.finiteCodim i
    exact LinearEquiv.finiteDimensional
      ((Submodule.quotEquivOfEq _ _ hf).symm.trans f.quotKerEquivRange).symm
  complete f hf := by
    simp only [D.lieAlgebra_subgroup] at hf ⊢
    obtain ⟨i₀, h₀⟩ := hopen
    obtain ⟨x, hx⟩ := D.profinite.complete f fun i j hij => (hf i j hij).2
    refine ⟨x, fun i => ⟨?_, hx i⟩⟩
    obtain ⟨j, hij, hj⟩ := directed_of (· ≤ ·) i i₀
    have e : x - f i = (x - f j) + (f j - f i) := by abel
    rw [e]
    exact add_mem (h₀ (D.profinite.antitone hj (hx j))) (hf i j hij).1
  exists_lie_mem x i := by
    simp only [D.lieAlgebra_subgroup]
    obtain ⟨i₀, h₀⟩ := hopen
    obtain ⟨j, hij, hj⟩ := directed_of (· ≤ ·) i i₀
    refine ⟨j, fun y hy => ?_⟩
    have hxy : ⁅x, y⁆ ∈ D.profinite.ideal j := LieSubmodule.lie_mem _ hy.2
    exact ⟨h₀ (D.profinite.antitone hj hxy), D.profinite.antitone hij hxy⟩

variable (V : Type*) [AddCommGroup V] [Module k V] [LieRingModule h V] [LieModule k h V]

/-- On a profinite datum with `𝔨` open, the objects of `Fil C^{K₀}` over the datum and over the Tate
datum `D.toTate` are the same: a vector killed by some `h_i ∩ 𝔨` is killed by some `h_j ⊆ 𝔨`.
See more: Raskin, W-algebras and Whittaker categories, §A.37, unnumbered, pdf p. 83.
Catalogue: rt-con-restricting-filtered-action-h0-arbitrary-subgroup-k. -/
def restrictedFilteredModuleEquivToTate
    (hopen : ∃ i₀, (D.profinite.ideal i₀ : LieSubalgebra k h) ≤ D.pair.lieAlgebra)
    (K₀ : Subgroup K) :
    D.RestrictedFilteredModule V K₀ ≃ (D.toTate hopen).RestrictedFilteredModule V K₀ where
  toFun R :=
    { toRestrictedModule := R.toRestrictedModule
      discrete := fun v => (R.discrete v).imp fun i hi x hx =>
        hi x (((D.lieAlgebra_subgroup i).le hx).2) }
  invFun R :=
    { toRestrictedModule := R.toRestrictedModule
      discrete := fun v => by
        obtain ⟨i, hi⟩ := R.discrete v
        obtain ⟨i₀, h₀⟩ := hopen
        obtain ⟨j, hij, hj⟩ := directed_of (· ≤ ·) i i₀
        exact ⟨j, fun x hx => hi x ((D.lieAlgebra_subgroup i).ge
          ⟨h₀ (D.profinite.antitone hj hx), D.profinite.antitone hij hx⟩)⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

end ProfiniteHarishChandraDatum

end LieAlgebra
