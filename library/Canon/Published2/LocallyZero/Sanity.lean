/-
Tests for locally zero singular cochains.
-/
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Lemmas.TopologicalTheories.SkeinFloer.CochainSheaf.Sections
import Canon.Published2.LocallyZero
import Mathlib.Topology.Sheaves.Stalks

/-!
# Tests for locally zero singular cochains

* For the identity of `X` and `K = X` a cochain is locally zero exactly when it vanishes on the
  simplices that are small for some open cover of `X`.
* In general a cochain of `Y` is locally zero near `K` along `f : Y → X` exactly when its germ at
  every point of `K` vanishes, for the direct image under `f` of the presheaf of singular cochains.
* In degree zero the locally zero cochains near `K` are the functions on `Y` that vanish on the
  preimage of a neighbourhood of `K`.
* A cochain supported on one simplex that is not constant is locally zero and is not zero.  A
  constant cochain with a non-zero value is not locally zero.
* The coboundary keeps locally zero cochains, and the complex of the locally zero cochains of `X`
  has no cohomology.
-/

namespace Published2.LocallyZero.Sanity

universe u v w

open AlgebraicTopology CategoryTheory Opposite Simplicial TopologicalSpace Topology

variable {R : Type w} [CommRing R] {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  {A : Type v} [AddCommGroup A] [Module R A]

/-- A cochain is locally zero near `K` along `f` exactly when every point of `K` has a neighbourhood
`U` such that the cochain vanishes on the simplices `σ` for which `f ∘ σ` lies in `U`. -/
theorem mem_iff_forall_simplex {f : Y → X} {K : Set X} {n : ℕ} {φ : singularCochain Y A n} :
    φ ∈ locallyZeroCochains R A f K n ↔ ∀ x ∈ K, ∃ U ∈ 𝓝 x,
      ∀ σ : (TopCat.toSSet.obj (TopCat.of Y)) _⦋n⦌,
        (∀ s, f (SingularSimplex.toMap σ s) ∈ U) → φ σ = 0 := by
  refine forall₂_congr fun x _ => exists_congr fun U => and_congr_right fun _ => ?_
  exact mem_relativeCochains_iff_forall

section Cover

/-- A cochain of `X` is locally zero, near `X` along the identity, exactly when it vanishes on the
simplices that lie in a member of some open cover of `X`. -/
theorem mem_id_univ_iff_isVanishingOnSmall {n : ℕ} {φ : singularCochain X A n} :
    φ ∈ locallyZeroCochains R A (id : X → X) Set.univ n ↔ ∃ 𝒰 : Set (Set X),
      (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ ∧ IsVanishingOnSmall 𝒰 φ := by
  rw [mem_iff_forall_simplex]
  constructor
  · intro h
    choose U hU hφ using fun x => h x trivial
    refine ⟨Set.range fun x => interior (U x), ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact isOpen_interior
    · exact Set.eq_univ_of_forall fun x => ⟨_, ⟨x, rfl⟩, mem_interior_iff_mem_nhds.2 (hU x)⟩
    · rintro σ ⟨_, ⟨x, rfl⟩, hσ⟩
      exact hφ x σ fun s => interior_subset (hσ ⟨s, rfl⟩)
  · rintro ⟨𝒰, ho, hc, hφ⟩ x -
    obtain ⟨U, hU, hx⟩ := Set.mem_sUnion.1 (hc.ge (Set.mem_univ x))
    refine ⟨U, (ho U hU).mem_nhds hx, fun σ hσ => hφ σ ⟨U, hU, ?_⟩⟩
    rintro _ ⟨s, rfl⟩
    exact hσ s

/-- **The notion of the source.** The locally zero cochains of `X` are the cochains relative to some
open cover of `X`. -/
theorem mem_id_univ_iff_mem_relativeSingularCochains {S M Z : Type u} [CommRing S] [AddCommGroup M]
    [Module S M] [TopologicalSpace Z] {n : ℕ} {φ : singularCochain Z M n} :
    φ ∈ locallyZeroCochains S M (id : Z → Z) Set.univ n ↔ ∃ 𝒰 : Set (Set Z),
      (∀ U ∈ 𝒰, IsOpen U) ∧ ⋃₀ 𝒰 = Set.univ ∧
        φ ∈ relativeSingularCochains S M (TopCat.of Z) 𝒰 n := by
  rw [mem_id_univ_iff_isVanishingOnSmall]
  refine exists_congr fun 𝒰 => and_congr_right fun _ => and_congr_right fun _ => ?_
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply]
  rfl

/-- The locally zero cochains of an open set are those that give the zero section of the sheaf of
singular cochains. -/
theorem mem_id_univ_iff_toSection_eq_zero {k : Type u} [CommRing k] {Z : TopCat.{u}} {U : Opens Z}
    {n : ℕ} {φ : singularCochain U k n} :
    φ ∈ locallyZeroCochains k k (id : U → U) Set.univ n ↔
      FarTopology.CochainSheaf.toSection k U φ = 0 :=
  mem_id_univ_iff_isVanishingOnSmall.trans
    (FarTopology.CochainSheaf.toSection_eq_zero_iff φ).symm

end Cover

section Germs

open FarTopology.CochainSheaf

variable {k : Type u} [CommRing k]

/-- **Germs.** A cochain of `Y` is locally zero near `K` along the continuous map `f : Y → X`
exactly when its germ at every point of `K` vanishes, for the direct image under `f` of the presheaf
of singular cochains of `Y`. -/
theorem mem_iff_germ_eq_zero (f : C(Y, X)) {K : Set X} {n : ℕ} {φ : singularCochain Y k n} :
    φ ∈ locallyZeroCochains k k f K n ↔ ∀ x ∈ K,
      ((TopCat.Presheaf.pushforward (ModuleCat.{u} k) (TopCat.ofHom f)).obj
        (cochainPresheaf k (TopCat.of Y) n)).germ ⊤ x trivial
          (singularCochainMap k k n ⟨Subtype.val, continuous_subtype_val⟩ φ) = 0 := by
  let F := (TopCat.Presheaf.pushforward (ModuleCat.{u} k) (TopCat.ofHom f)).obj
    (cochainPresheaf k (TopCat.of Y) n)
  let s : F.obj (op ⊤) := singularCochainMap k k n ⟨Subtype.val, continuous_subtype_val⟩ φ
  -- the restriction of `φ` to the preimage of an open set
  have hres : ∀ W : Opens X, F.map (homOfLE (le_top : W ≤ ⊤)).op s = 0 ↔
      φ ∈ relativeCochains k Y k (f ⁻¹' W) n := fun W => Iff.rfl
  refine forall₂_congr fun x _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨U, hU, hφ⟩
    obtain ⟨W, hWU, hW, hx⟩ := mem_nhds_iff.1 hU
    have h0 := (hres ⟨W, hW⟩).2 (relativeCochains_le_of_subset (Set.preimage_mono hWU) n hφ)
    have h1 := F.germ_res_apply (homOfLE (le_top : (⟨W, hW⟩ : Opens X) ≤ ⊤)) x hx s
    rw [h0, map_zero] at h1
    exact h1.symm
  · obtain ⟨W, hx, iU, iV, h1⟩ := F.germ_eq (U := ⊤) (V := ⊤) x trivial trivial s 0 (by rw [map_zero]; exact h)
    rw [map_zero] at h1
    exact ⟨W, W.isOpen.mem_nhds hx, (hres W).1 h1⟩

end Germs

section Examples

/-- **Degree zero.** The locally zero cochains of degree zero are the functions on `Y` that vanish
on the preimage of a neighbourhood of `K`. -/
theorem mem_zero_iff {f : Y → X} {K : Set X} {φ : singularCochain Y A 0} :
    φ ∈ locallyZeroCochains R A f K 0 ↔
      ∀ᶠ x in 𝓝ˢ K, ∀ y, f y = x → φ (SingularSimplex.vertexAt y) = 0 := by
  rw [eventually_nhdsSet_iff_forall, mem_iff_forall_simplex]
  refine forall₂_congr fun x _ => ⟨?_, fun h => ?_⟩
  · rintro ⟨U, hU, h⟩
    filter_upwards [hU] with z hz y hy
    exact h _ fun s => by rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap,
      ContinuousMap.const_apply, hy]
  · refine ⟨_, h, fun σ hσ => ?_⟩
    obtain ⟨y, rfl⟩ := SingularSimplex.exists_vertexAt σ
    have := hσ default y
    rw [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at this
    exact this rfl

open Classical in
/-- **A locally zero cochain that is not zero.** In a space whose points are closed, the cochain
with the value `a` at a simplex that is not constant, and zero elsewhere, is locally zero. -/
theorem single_mem [T1Space X] {n : ℕ} (σ : (TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌)
    {s t : stdSimplex ℝ (Fin (n + 1))}
    (h : SingularSimplex.toMap σ s ≠ SingularSimplex.toMap σ t) (a : A) :
    (Pi.single σ a : singularCochain X A n) ∈ locallyZeroCochains R A (id : X → X) Set.univ n := by
  refine mem_iff_forall_simplex.2 fun x _ => ?_
  -- the simplex takes a value other than `x`
  obtain ⟨r, hr⟩ : ∃ r, SingularSimplex.toMap σ r ≠ x := by
    by_contra! h0
    exact h ((h0 s).trans (h0 t).symm)
  refine ⟨{SingularSimplex.toMap σ r}ᶜ, isOpen_compl_singleton.mem_nhds hr.symm, fun τ hτ => ?_⟩
  rw [Pi.single_apply, if_neg]
  rintro rfl
  exact hτ r rfl

/-- **Constant cochains.** A constant cochain with a non-zero value is not locally zero near a point
of the image of `f`. -/
theorem const_not_mem {f : Y → X} {K : Set X} {y : Y} (hy : f y ∈ K) (n : ℕ) {a : A} (ha : a ≠ 0) :
    (fun _ => a : singularCochain Y A n) ∉ locallyZeroCochains R A f K n := by
  intro h
  obtain ⟨U, hU, h0⟩ := mem_iff_forall_simplex.1 h _ hy
  exact ha (h0 (SingularSimplex.ofMap (.const _ y)) fun s => by
    rw [SingularSimplex.toMap_ofMap]
    exact mem_of_mem_nhds hU)

/-- Along a constant map with its value in `K` only the zero cochain is locally zero. -/
theorem mem_const_iff {K : Set X} {x : X} (hx : x ∈ K) {n : ℕ} {φ : singularCochain Y A n} :
    φ ∈ locallyZeroCochains R A (fun _ => x) K n ↔ φ = 0 := by
  constructor
  · intro h
    obtain ⟨U, hU, h0⟩ := mem_iff_forall_simplex.1 h x hx
    exact funext fun σ => h0 σ fun _ => mem_of_mem_nhds hU
  · rintro rfl
    exact zero_mem _

/-- The coboundary of a locally zero cochain is locally zero. -/
theorem singularCoboundary_mem {f : Y → X} {K : Set X} {n : ℕ} {φ : singularCochain Y A n}
    (hφ : φ ∈ locallyZeroCochains R A f K n) :
    singularCoboundary R Y A n φ ∈ locallyZeroCochains R A f K (n + 1) := fun x hx => by
  obtain ⟨U, hU, h⟩ := hφ x hx
  exact ⟨U, hU, singularCoboundary_mem_relativeCochains_of_mem h⟩

/-- **The complex of the locally zero cochains of `X` has no cohomology.** A locally zero cocycle of
positive degree is the coboundary of a locally zero cochain. -/
theorem exists_singularCoboundary_eq {n : ℕ} {φ : singularCochain X A (n + 1)}
    (hφ : φ ∈ locallyZeroCochains R A (id : X → X) Set.univ (n + 1))
    (hδ : singularCoboundary R X A (n + 1) φ = 0) :
    ∃ ψ ∈ locallyZeroCochains R A (id : X → X) Set.univ n, singularCoboundary R X A n ψ = φ := by
  obtain ⟨𝒰, ho, hc, h⟩ := mem_id_univ_iff_isVanishingOnSmall.1 hφ
  have hc' : ⋃ V ∈ 𝒰, interior V = Set.univ := by
    rw [← hc, Set.sUnion_eq_biUnion]
    exact Set.iUnion₂_congr fun V hV => (ho V hV).interior_eq
  obtain ⟨ψ, hψ, e⟩ := (exists_small_cochain_operators (R := R) (A := A) hc').2.2 n φ h hδ
  exact ⟨ψ, mem_id_univ_iff_isVanishingOnSmall.2 ⟨𝒰, ho, hc, hψ⟩, e⟩

end Examples

end Published2.LocallyZero.Sanity
