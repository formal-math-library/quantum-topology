import Canon.RepresentationTheory.Smooth.ParabolicLevi.Chamber
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

noncomputable section

open Set

namespace ParabolicLeviChamberSanity

section PGL2

variable (R : Type*) [CommRing R] [CharZero R]

/-- The roots `±α` of `PGL₂` in `X^*(A) = Hom(R, R)`: `α = id`. -/
def rootP : Fin 2 ↪ Module.Dual R R :=
  ⟨fun i => (![1, -1] : Fin 2 → R) i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

/-- The coroots `±α^∨ = ±2` of `PGL₂` in `X_*(A) = R`. -/
def corootP : Fin 2 ↪ R :=
  ⟨![2, -2], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] theorem rootP_apply (i : Fin 2) :
    rootP R i = (![1, -1] : Fin 2 → R) i • LinearMap.id := rfl

@[simp] theorem corootP_apply (i : Fin 2) : corootP R i = ![2, -2] i := rfl

/-- The root datum of `PGL₂` over `R`: `⟨α, x⟩ = x`, `α^∨ = 2`. -/
def pgl2 : RootPairing (Fin 2) R (Module.Dual R R) R where
  toLinearMap := (Module.Dual.eval R R).flip
  root := rootP R
  coroot := corootP R
  root_coroot_two i := by fin_cases i <;> norm_num [rootP_apply, corootP_apply]
  reflectionPerm _ := Equiv.swap 0 1
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> ext <;> norm_num [rootP_apply, corootP_apply]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> norm_num [rootP_apply, corootP_apply]

theorem pairing_root (i : Fin 2) (x : R) :
    (pgl2 R).toLinearMap ((pgl2 R).root i) x = ![1, -1] i * x := by
  rfl

theorem coroot_apply (i : Fin 2) : (pgl2 R).coroot i = ![2, -2] i := rfl

theorem leviRootSet_zero : (pgl2 R).leviRootSet {0} = ∅ := by
  ext i; fin_cases i <;> simp [RootPairing.leviRootSet, RootPairing.negRootSet, pgl2]

theorem leviRootSet_one : (pgl2 R).leviRootSet {1} = ∅ := by
  ext i; fin_cases i <;> simp [RootPairing.leviRootSet, RootPairing.negRootSet, pgl2]

theorem leviRootSet_univ : (pgl2 R).leviRootSet univ = univ := by
  ext i; simp [RootPairing.leviRootSet, RootPairing.negRootSet]

theorem unip_zero : (pgl2 R).unipotentRadicalRootSet {0} = {0} := by
  rw [RootPairing.unipotentRadicalRootSet, leviRootSet_zero, sdiff_empty]

theorem unip_one : (pgl2 R).unipotentRadicalRootSet {1} = {1} := by
  rw [RootPairing.unipotentRadicalRootSet, leviRootSet_one, sdiff_empty]

theorem separating_index : (pgl2 R).unipotentRadicalRootSet {0} ∩
    (pgl2 R).negRootSet ((pgl2 R).unipotentRadicalRootSet {1}) = {0} := by
  rw [unip_zero, unip_one]; ext i; fin_cases i <;> simp [RootPairing.negRootSet, pgl2]

variable [IsDomain R]

/-- The base `{α}` of `PGL₂` (the Borel `{0}`). -/
def pgl2Base : (pgl2 R).Base where
  support := {0}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by
      simpa [pgl2, rootP_apply] using LinearMap.congr_fun h 1
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton' fun r h => by simpa [pgl2, corootP_apply] using h
  root_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by ext; simp [pgl2, rootP_apply]⟩)
  coroot_mem_or_neg_mem i := by
    fin_cases i
    · exact Or.inl (AddSubmonoid.subset_closure ⟨0, by simp, rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨0, by simp, by simp [pgl2, corootP_apply]⟩)

theorem isPos_zero : (pgl2Base R).IsPos 0 :=
  RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self 0)

theorem isPos_iff : ∀ i : Fin 2, (pgl2Base R).IsPos i ↔ i = 0
  | 0 => ⟨fun _ => rfl, fun _ => isPos_zero R⟩
  | 1 => ⟨fun h1 => ((RootPairing.Base.IsPos.neg_iff_not (pgl2Base R) 0).mp h1
      (isPos_zero R)).elim, fun h => absurd h (by decide)⟩

end PGL2

section Chambers

theorem image_val_connectedComponentIn {X : Type*} [TopologicalSpace X] {U : Set X} {T : Set U}
    {x : U} (hx : x ∈ T) :
    Subtype.val '' connectedComponentIn T x = connectedComponentIn (Subtype.val '' T) x.1 := by
  refine Subset.antisymm (continuous_subtype_val.continuousOn.image_connectedComponentIn_subset hx)
    ?_
  have hK : connectedComponentIn (Subtype.val '' T) x.1 ⊆ Subtype.val '' T :=
    connectedComponentIn_subset _ _
  have hKr : Subtype.val '' (Subtype.val ⁻¹' connectedComponentIn (Subtype.val '' T) x.1 : Set U) =
      connectedComponentIn (Subtype.val '' T) x.1 :=
    image_preimage_eq_of_subset (hK.trans (image_subset_range _ _))
  rw [← hKr]
  refine image_mono (IsPreconnected.subset_connectedComponentIn ?_ ?_ ?_)
  · rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, hKr]
    exact isPreconnected_connectedComponentIn
  · exact mem_connectedComponentIn (mem_image_of_mem _ hx)
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hK hy
    rwa [Subtype.val_injective hzy] at hz

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module ℝ M] [Module ℝ N]
  (P : RootPairing ι ℝ M N)

theorem image_val_regular (L : Set ι) :
    Subtype.val '' (⋃ H ∈ (P.rootArrangement L).hyperplanes, (H : Set (P.rootVanishingSubspace L)))ᶜ
      = (P.rootVanishingSubspace L : Set N) \ ⋃ H ∈ P.leviWalls L, (H : Set N) := by
  ext v
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨w.2, fun hmem => ?_⟩
    obtain ⟨_, ⟨H, hH, rfl⟩, w', hw', e⟩ := mem_iUnion₂.mp hmem
    exact hw (mem_iUnion₂.mpr ⟨H, hH, Subtype.val_injective e ▸ hw'⟩)
  · rintro ⟨hv, h⟩
    refine ⟨⟨v, hv⟩, fun hmem => ?_, rfl⟩
    obtain ⟨H, hH, hvH⟩ := mem_iUnion₂.mp hmem
    exact h (mem_iUnion₂.mpr ⟨_, ⟨H, hH, rfl⟩, ⟨_, hvH, rfl⟩⟩)

theorem leviWalls_eq_empty_of_eq_bot {L : Set ι} (h : P.rootVanishingSubspace L = ⊥) :
    P.leviWalls L = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro _ ⟨_, ⟨i, -, hi, rfl⟩, rfl⟩
  refine hi (LinearMap.ext fun ⟨y, hy⟩ => ?_)
  have hy0 : y = 0 := (Submodule.mem_bot ℝ).mp (h ▸ hy)
  subst hy0
  simp

variable [TopologicalSpace N] [IsTopologicalAddGroup N] [ContinuousSMul ℝ N] [T2Space N]
  [FiniteDimensional ℝ N]

/-- Agreement (reuse): the chambers in `a_M` are the chambers of `rootArrangement L` on the subtype
`a_M`, for every `L`; in particular for a Levi `L = leviRootSet Ψ`, `b.IsParabolicRootSet Ψ`.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem isLeviChamber_iff_rootArrangement (L : Set ι) (D : Set (P.rootVanishingSubspace L)) :
    (P.rootArrangement L).IsChamber D ↔ P.IsLeviChamber L (Subtype.val '' D) :=
  ⟨fun h => ⟨D, h, rfl⟩, fun ⟨_, h, e⟩ => Subtype.val_injective.image_injective e ▸ h⟩

/-- Agreement with §12.4 read in `a`: the chambers in `a_M` are the connected components, in `a`,
of `a_M ∖ ⋃ walls`.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem isLeviChamber_iff (L : Set ι) (C : Set N) : P.IsLeviChamber L C ↔
    ∃ x ∈ (P.rootVanishingSubspace L : Set N) \ ⋃ H ∈ P.leviWalls L, (H : Set N),
      C = connectedComponentIn
        ((P.rootVanishingSubspace L : Set N) \ ⋃ H ∈ P.leviWalls L, (H : Set N)) x := by
  rw [← image_val_regular]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, mem_image_of_mem _ hx, image_val_connectedComponentIn hx⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, (image_val_connectedComponentIn hx).symm⟩

/-- `a_M = 0` (e.g. `M = G` semisimple): no walls, and `{0}` is the chamber.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem isLeviChamber_zero_of_eq_bot {L : Set ι} (h : P.rootVanishingSubspace L = ⊥) :
    P.IsLeviChamber L {0} := by
  have hS : ((P.rootVanishingSubspace L : Set N) \ ⋃ H ∈ P.leviWalls L, (H : Set N)) = {0} := by
    rw [leviWalls_eq_empty_of_eq_bot P h, h]; simp
  rw [isLeviChamber_iff]
  refine ⟨0, by rw [hS]; exact mem_singleton 0, ?_⟩
  rw [hS]
  exact (Subset.antisymm (connectedComponentIn_subset _ _)
    (singleton_subset_iff.mpr (mem_connectedComponentIn (mem_singleton 0)))).symm

end Chambers

theorem rootVanishingSubspace_univ : (pgl2 ℝ).rootVanishingSubspace univ = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  have h0 := hx 0 (mem_univ 0)
  rw [pairing_root] at h0
  simpa using h0

theorem rootVanishingSubspace_zero : (pgl2 ℝ).rootVanishingSubspace {0} = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  simp only [RootPairing.rootVanishingSubspace, Submodule.mem_iInf, LinearMap.mem_ker] at hx
  have h0 := hx 0 (mem_singleton 0)
  rw [pairing_root] at h0
  simpa using h0

theorem root_zero_notMem_rootSubsystem_empty : (0 : Fin 2) ∉ (pgl2 ℝ).rootSubsystem ∅ := by
  intro h
  simp only [RootPairing.rootSubsystem, image_empty, Submodule.span_empty, mem_ofPred_eq,
    Submodule.mem_bot] at h
  have := LinearMap.congr_fun h 1
  rw [show (pgl2 ℝ).root 0 = rootP ℝ 0 from rfl, rootP_apply] at this
  norm_num at this

/-- `M = A`: the walls in `a = ℝ` are the single hyperplane `ker α = 0`.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem leviWalls_empty : (pgl2 ℝ).leviWalls ∅ = {⊥} := by
  have hker : ∀ i : Fin 2, Submodule.map ((pgl2 ℝ).rootVanishingSubspace ∅).subtype
      (LinearMap.ker (((pgl2 ℝ).toLinearMap ((pgl2 ℝ).root i)).domRestrict
        ((pgl2 ℝ).rootVanishingSubspace ∅))) = ⊥ := by
    intro i
    rw [eq_bot_iff]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.domRestrict_apply, pairing_root] at hx
    rw [Submodule.mem_bot, Submodule.subtype_apply]
    fin_cases i <;> simpa using hx
  ext H
  rw [mem_singleton_iff]
  constructor
  · rintro ⟨_, ⟨i, -, -, rfl⟩, rfl⟩
    exact hker i
  · rintro rfl
    refine ⟨_, ⟨0, root_zero_notMem_rootSubsystem_empty, fun h => ?_, rfl⟩, hker 0⟩
    have := LinearMap.congr_fun h ⟨1, by simp [RootPairing.rootVanishingSubspace]⟩
    rw [LinearMap.domRestrict_apply, pairing_root] at this
    norm_num at this

/-- Degenerate (`M = G`): `a_G = 0` carries no walls.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem leviWalls_univ : (pgl2 ℝ).leviWalls univ = ∅ :=
  leviWalls_eq_empty_of_eq_bot _ rootVanishingSubspace_univ

/-- Degenerate (`M = G`): `a_G = 0` for `PGL₂`, no walls, and `{0}` is a chamber.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem isLeviChamber_univ : (pgl2 ℝ).IsLeviChamber univ {0} :=
  isLeviChamber_zero_of_eq_bot _ rootVanishingSubspace_univ

/-- Off the Levi sets (`L = {α}` without `-α`): the root `-α`, vanishing on `a_L = 0`, cuts out no
wall, so `{0}` is still a chamber (walls cut out by every root, vanishing or not, would leave none).
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem isLeviChamber_nonLevi : (pgl2 ℝ).IsLeviChamber {0} {0} :=
  isLeviChamber_zero_of_eq_bot _ rootVanishingSubspace_zero

theorem regular_empty : ((pgl2 ℝ).rootVanishingSubspace ∅ : Set ℝ) \
    ⋃ H ∈ (pgl2 ℝ).leviWalls ∅, (H : Set ℝ) = {0}ᶜ := by
  rw [leviWalls_empty]
  ext x
  simp [RootPairing.rootVanishingSubspace]

/-- `M = A`: the wall `0` lies in no Weyl chamber.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem zero_not_mem_of_isLeviChamber_empty {C : Set ℝ} (hC : (pgl2 ℝ).IsLeviChamber ∅ C) :
    (0 : ℝ) ∉ C := by
  rw [isLeviChamber_iff, regular_empty] at hC
  obtain ⟨x, -, rfl⟩ := hC
  exact fun h0 => connectedComponentIn_subset _ _ h0 rfl

/-- `M = A`: `1` and `-1` lie in different Weyl chambers (the wall separates them).
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem not_one_and_neg_one_mem {C : Set ℝ} (hC : (pgl2 ℝ).IsLeviChamber ∅ C) :
    ¬ ((1 : ℝ) ∈ C ∧ (-1 : ℝ) ∈ C) := by
  rintro ⟨h1, h2⟩
  apply zero_not_mem_of_isLeviChamber_empty hC
  rw [isLeviChamber_iff] at hC
  obtain ⟨x, -, rfl⟩ := hC
  exact isPreconnected_connectedComponentIn.Icc_subset h2 h1 ⟨by norm_num, by norm_num⟩

/-- `M = A`: the regular element `1` lies in a Weyl chamber.
Catalogue: nt-def-walls-and-chambers-of-a-parabolic-levi-decomposition. -/
theorem exists_isLeviChamber_one_mem : ∃ C, (pgl2 ℝ).IsLeviChamber ∅ C ∧ (1 : ℝ) ∈ C := by
  have h1 : (1 : ℝ) ∈ ((pgl2 ℝ).rootVanishingSubspace ∅ : Set ℝ) \
      ⋃ H ∈ (pgl2 ℝ).leviWalls ∅, (H : Set ℝ) := by
    rw [regular_empty]; norm_num
  exact ⟨_, (isLeviChamber_iff _ _ _).mpr ⟨1, h1, rfl⟩, mem_connectedComponentIn h1⟩

/-- `M = A`, `P = B`, `P' = B'` opposite: the collection is the single image of `α^∨ = 2`.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem separatingCorootImages_borel :
    (pgl2 ℤ).separatingCorootImages {0} {1} = {(pgl2 ℤ).leviProjection {0} 2} := by
  rw [RootPairing.separatingCorootImages, separating_index, image_singleton, image_singleton]
  rfl

/-- `M = A`: `β_{B,B'}` is the image of the coroot `α^∨ = 2` positive for `B`, negative for `B'`.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem adjacentParabolicCoroot_borel :
    (pgl2 ℤ).adjacentParabolicCoroot {0} {1} = (pgl2 ℤ).leviProjection {0} 2 := by
  have hS := separatingCorootImages_borel
  have hex : ∃ β ∈ (pgl2 ℤ).separatingCorootImages {0} {1},
      ∀ γ ∈ (pgl2 ℤ).separatingCorootImages {0} {1}, ∃ n : ℕ, 0 < n ∧ γ = n • β :=
    ⟨(pgl2 ℤ).leviProjection {0} 2, by rw [hS]; exact mem_singleton _, fun γ hγ =>
      ⟨1, one_pos, by rw [hS, mem_singleton_iff] at hγ; rw [hγ, one_smul]⟩⟩
  have hmem : ∀ x ∈ (pgl2 ℤ).separatingCorootImages {0} {1},
      x = (pgl2 ℤ).leviProjection {0} 2 := fun x hx => by rw [hS] at hx; exact hx
  unfold RootPairing.adjacentParabolicCoroot
  rw [dif_pos hex]
  exact hmem _ hex.choose_spec.1

/-- `β_{B,B'} ≠ 0` in `Λ_A = ℤ` (not the junk value).
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem adjacentParabolicCoroot_borel_ne_zero : (pgl2 ℤ).adjacentParabolicCoroot {0} {1} ≠ 0 := by
  rw [adjacentParabolicCoroot_borel, RootPairing.leviProjection, Submodule.mkQ_apply, Ne,
    Submodule.Quotient.mk_eq_zero, RootPairing.leviCorootSpan, leviRootSet_zero, image_empty,
    Submodule.span_empty,
    Submodule.mem_bot]
  norm_num

theorem separating_index_zero_zero : (pgl2 ℤ).unipotentRadicalRootSet {0} ∩
    (pgl2 ℤ).negRootSet ((pgl2 ℤ).unipotentRadicalRootSet {0}) = ∅ := by
  rw [unip_zero]; ext i; fin_cases i <;> simp [RootPairing.negRootSet, pgl2]

theorem separating_index_one_zero : (pgl2 ℤ).unipotentRadicalRootSet {1} ∩
    (pgl2 ℤ).negRootSet ((pgl2 ℤ).unipotentRadicalRootSet {0}) = {1} := by
  rw [unip_zero, unip_one]; ext i; fin_cases i <;> simp [RootPairing.negRootSet, pgl2]

/-- Degenerate (`P = P'`): the collection is empty.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem separatingCorootImages_self : (pgl2 ℤ).separatingCorootImages {0} {0} = ∅ := by
  rw [RootPairing.separatingCorootImages, separating_index_zero_zero, image_empty, image_empty]

/-- Degenerate (`P = P'`, empty collection): `β_{B,B}` is the junk value `0`.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem adjacentParabolicCoroot_self : (pgl2 ℤ).adjacentParabolicCoroot {0} {0} = 0 := by
  unfold RootPairing.adjacentParabolicCoroot
  rw [dif_neg]
  rintro ⟨β, hβ, -⟩
  rw [separatingCorootImages_self] at hβ
  exact hβ

/-- `M = A`, the Borels swapped: `β_{B',B}` is the image of `-α^∨ = -2`, the coroot positive for
`B'` and negative for `B`.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem adjacentParabolicCoroot_borel_swap :
    (pgl2 ℤ).adjacentParabolicCoroot {1} {0} = (pgl2 ℤ).leviProjection {1} (-2) := by
  have hS : (pgl2 ℤ).separatingCorootImages {1} {0} = {(pgl2 ℤ).leviProjection {1} (-2)} := by
    rw [RootPairing.separatingCorootImages, separating_index_one_zero, image_singleton,
      image_singleton]
    rfl
  have hex : ∃ β ∈ (pgl2 ℤ).separatingCorootImages {1} {0},
      ∀ γ ∈ (pgl2 ℤ).separatingCorootImages {1} {0}, ∃ n : ℕ, 0 < n ∧ γ = n • β :=
    ⟨(pgl2 ℤ).leviProjection {1} (-2), by rw [hS]; exact mem_singleton _, fun γ hγ =>
      ⟨1, one_pos, by rw [hS, mem_singleton_iff] at hγ; rw [hγ, one_smul]⟩⟩
  have hmem : ∀ x ∈ (pgl2 ℤ).separatingCorootImages {1} {0},
      x = (pgl2 ℤ).leviProjection {1} (-2) := fun x hx => by rw [hS] at hx; exact hx
  unfold RootPairing.adjacentParabolicCoroot
  rw [dif_pos hex]
  exact hmem _ hex.choose_spec.1

/-- The roots `±α, ±2α` of the non-reduced rank-one pairing `BC₁` in `X^*(A) = Hom(ℤ, ℤ)`. -/
def rootBC : Fin 4 ↪ Module.Dual ℤ ℤ :=
  ⟨fun i => (![1, -1, 2, -2] : Fin 4 → ℤ) i • LinearMap.id, fun i j h => by
    have := LinearMap.congr_fun h 1
    fin_cases i <;> fin_cases j <;> first | rfl | norm_num at this⟩

/-- The coroots `±α^∨ = ±2`, `±(2α)^∨ = ±1` of `BC₁` in `X_*(A) = ℤ`. -/
def corootBC : Fin 4 ↪ ℤ :=
  ⟨![2, -2, 1, -1], fun i j h => by fin_cases i <;> fin_cases j <;> first | rfl | norm_num at h⟩

@[simp] theorem rootBC_apply (i : Fin 4) :
    rootBC i = (![1, -1, 2, -2] : Fin 4 → ℤ) i • LinearMap.id := rfl

@[simp] theorem corootBC_apply (i : Fin 4) : corootBC i = ![2, -2, 1, -1] i := rfl

/-- Every reflection of `BC₁` is `-1`: it swaps `α ↔ -α` and `2α ↔ -2α`. -/
def negPermBC : Fin 4 ≃ Fin 4 := ⟨![1, 0, 3, 2], ![1, 0, 3, 2], by decide, by decide⟩

/-- The non-reduced root pairing `BC₁` over `ℤ`: `⟨kα, x⟩ = kx`, `α^∨ = 2`, `(2α)^∨ = 1`. -/
def bc1 : RootPairing (Fin 4) ℤ (Module.Dual ℤ ℤ) ℤ where
  toLinearMap := (Module.Dual.eval ℤ ℤ).flip
  root := rootBC
  coroot := corootBC
  root_coroot_two i := by fin_cases i <;> rfl
  reflectionPerm _ := negPermBC
  reflectionPerm_root i j := by
    fin_cases i <;> fin_cases j <;> ext <;> simp [rootBC_apply, corootBC_apply, negPermBC]
  reflectionPerm_coroot i j := by
    fin_cases i <;> fin_cases j <;> simp [rootBC_apply, corootBC_apply, negPermBC]

theorem bc1_negRootSet_pos : bc1.negRootSet {1, 3} = {0, 2} := by
  ext i; fin_cases i <;> simp [RootPairing.negRootSet, bc1, negPermBC]

theorem bc1_leviRootSet_pos : bc1.leviRootSet {0, 2} = ∅ := by
  ext i; fin_cases i <;> simp [RootPairing.leviRootSet, RootPairing.negRootSet, bc1, negPermBC]

theorem bc1_leviRootSet_neg : bc1.leviRootSet {1, 3} = ∅ := by
  ext i; fin_cases i <;> simp [RootPairing.leviRootSet, RootPairing.negRootSet, bc1, negPermBC]

theorem bc1_separating_index : bc1.unipotentRadicalRootSet {0, 2} ∩
    bc1.negRootSet (bc1.unipotentRadicalRootSet {1, 3}) = {0, 2} := by
  rw [RootPairing.unipotentRadicalRootSet, RootPairing.unipotentRadicalRootSet,
    bc1_leviRootSet_pos, bc1_leviRootSet_neg, sdiff_empty, sdiff_empty, bc1_negRootSet_pos,
    inter_self]

theorem bc1_leviProjection_inj (x y : ℤ) :
    bc1.leviProjection {0, 2} x = bc1.leviProjection {0, 2} y ↔ x = y := by
  rw [RootPairing.leviProjection, Submodule.mkQ_apply, Submodule.mkQ_apply,
    Submodule.Quotient.eq, RootPairing.leviCorootSpan, bc1_leviRootSet_pos, image_empty,
    Submodule.span_empty, Submodule.mem_bot, sub_eq_zero]

/-- `BC₁`, `M = A`, `P = B` (roots `α, 2α`), `P' = B̄`: the collection has the two members
`π(α^∨) = π 2` and `π((2α)^∨) = π 1`, one twice the other.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem separatingCorootImages_bc1 : bc1.separatingCorootImages {0, 2} {1, 3} =
    {bc1.leviProjection {0, 2} 1, bc1.leviProjection {0, 2} 2} ∧
    bc1.leviProjection {0, 2} 2 = 2 • bc1.leviProjection {0, 2} 1 ∧
    bc1.leviProjection {0, 2} 1 ≠ bc1.leviProjection {0, 2} 2 := by
  refine ⟨?_, by rw [← map_nsmul]; rfl, fun h => by
    have := (bc1_leviProjection_inj 1 2).mp h; norm_num at this⟩
  rw [RootPairing.separatingCorootImages, bc1_separating_index, image_pair, image_pair]
  exact pair_comm _ _

/-- `BC₁`, `M = A`: `β_{B,B̄}` is the generator `π((2α)^∨) = π 1` of the collection
`{π 1, π 2}`, not its multiple `π(α^∨) = π 2`.
Catalogue: nt-def-the-element-p-p-for-adjacent-parabolic-subgroups. -/
theorem adjacentParabolicCoroot_bc1 :
    bc1.adjacentParabolicCoroot {0, 2} {1, 3} = bc1.leviProjection {0, 2} 1 ∧
    bc1.adjacentParabolicCoroot {0, 2} {1, 3} ≠ bc1.leviProjection {0, 2} 2 := by
  obtain ⟨hS, h2, hne⟩ := separatingCorootImages_bc1
  have hex : ∃ β ∈ bc1.separatingCorootImages {0, 2} {1, 3},
      ∀ γ ∈ bc1.separatingCorootImages {0, 2} {1, 3}, ∃ n : ℕ, 0 < n ∧ γ = n • β := by
    refine ⟨bc1.leviProjection {0, 2} 1, by rw [hS]; exact mem_insert _ _, fun γ hγ => ?_⟩
    rw [hS, mem_insert_iff, mem_singleton_iff] at hγ
    rcases hγ with rfl | rfl
    · exact ⟨1, one_pos, (one_smul _ _).symm⟩
    · exact ⟨2, two_pos, h2⟩
  have key : ∀ β ∈ bc1.separatingCorootImages {0, 2} {1, 3},
      (∀ γ ∈ bc1.separatingCorootImages {0, 2} {1, 3}, ∃ n : ℕ, 0 < n ∧ γ = n • β) →
        β = bc1.leviProjection {0, 2} 1 := by
    intro β hmem hall
    rw [hS, mem_insert_iff, mem_singleton_iff] at hmem
    refine hmem.resolve_right fun h => ?_
    obtain ⟨n, -, hn⟩ := hall _ (by rw [hS]; exact mem_insert _ _)
    rw [h, ← map_nsmul, bc1_leviProjection_inj, nsmul_eq_mul] at hn
    omega
  have hβ : bc1.adjacentParabolicCoroot {0, 2} {1, 3} = bc1.leviProjection {0, 2} 1 := by
    unfold RootPairing.adjacentParabolicCoroot
    rw [dif_pos hex]
    exact key _ hex.choose_spec.1 hex.choose_spec.2
  rw [hβ]
  exact ⟨rfl, hne⟩

/-- Degenerate: `0` is `B`-dominant (the closed chamber).
Catalogue: nt-def-dominant-element-relative-to-a-weyl-chamber. -/
theorem isChamberDominant_zero : (pgl2Base ℤ).IsChamberDominant (0 : ℤ) := fun i _ => by simp

/-- `1` is `B`-dominant.
Catalogue: nt-def-dominant-element-relative-to-a-weyl-chamber. -/
theorem isChamberDominant_one : (pgl2Base ℤ).IsChamberDominant (1 : ℤ) := by
  intro i hi
  rw [isPos_iff] at hi
  subst hi
  rw [pairing_root]; norm_num

/-- Non-instance: `-1` is not `B`-dominant.
Catalogue: nt-def-dominant-element-relative-to-a-weyl-chamber. -/
theorem not_isChamberDominant_neg_one : ¬ (pgl2Base ℤ).IsChamberDominant (-1 : ℤ) := fun h => by
  have := h 0 (isPos_zero ℤ)
  rw [pairing_root] at this
  norm_num at this

/-- Agreement: dominance for all roots of `Lie N` is dominance for the simple roots (`PGL₂`).
Catalogue: nt-def-dominant-element-relative-to-a-weyl-chamber. -/
theorem isChamberDominant_iff (μ : ℤ) :
    (pgl2Base ℤ).IsChamberDominant μ ↔ (pgl2Base ℤ).IsDominantCocharacter μ := by
  constructor
  · intro h i hi
    have hi' : i = 0 := Finset.mem_singleton.mp hi
    subst hi'
    exact h 0 (isPos_zero ℤ)
  · intro h i hi
    rw [isPos_iff] at hi
    subst hi
    exact h 0 (Finset.mem_singleton_self 0)

/-- Agreement, in general: `B`-dominance for all roots of `Lie N` is dominance for the simple roots
(a positive root is a sum of simple roots, `IsPos.induction_on_add`).
Catalogue: nt-def-dominant-element-relative-to-a-weyl-chamber. -/
theorem isChamberDominant_iff_isDominantCocharacter {ι M N : Type*} [Finite ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) (μ : N) :
    b.IsChamberDominant μ ↔ b.IsDominantCocharacter μ := by
  refine ⟨fun h i hi => h i (b.isPos_of_mem_support hi), fun h i hi => ?_⟩
  refine hi.induction_on_add (p := fun i => 0 ≤ P.toLinearMap (P.root i) μ) (fun j hj => h j hj)
    fun i j k hk hi hj => ?_
  rw [hk, map_add, LinearMap.add_apply]
  exact add_nonneg hi (h j hj)

theorem nonneg_of_mem_hull (x : ℝ)
    (hx : x ∈ PointedCone.hull ℝ ((pgl2 ℝ).coroot '' {i | (pgl2Base ℝ).IsPos i})) : 0 ≤ x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [mem_ofPred_eq, isPos_iff] at hi
    subst hi
    show (0 : ℝ) ≤ 2
    norm_num
  | zero => exact le_rfl
  | add y z _ _ hy hz => exact add_nonneg hy hz
  | smul c y _ hy => exact mul_nonneg c.2 hy

theorem even_of_mem_hull (x : ℤ)
    (hx : x ∈ PointedCone.hull ℤ ((pgl2 ℤ).coroot '' {i | (pgl2Base ℤ).IsPos i})) : Even x := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, hi, rfl⟩ := hy
    rw [mem_ofPred_eq, isPos_iff] at hi
    subst hi
    show Even (2 : ℤ)
    exact even_two
  | zero => exact Even.zero
  | add y z _ _ hy hz => exact hy.add hz
  | smul c y _ hy => exact hy.mul_left _

/-- On `a = ℝ`: `0 ≤_B 1`, as `1 = ½ α^∨` (real coefficients).
Catalogue: nt-not-dominance-order-relative-to-a-chamber. -/
theorem corootConeLE_zero_one : (pgl2Base ℝ).CorootConeLE (0 : ℝ) 1 := by
  have h2 : (pgl2 ℝ).coroot 0 ∈
      PointedCone.hull ℝ ((pgl2 ℝ).coroot '' {i | (pgl2Base ℝ).IsPos i}) :=
    PointedCone.subset_hull ⟨0, isPos_zero ℝ, rfl⟩
  have he : (1 : ℝ) - 0 = (⟨1 / 2, by norm_num⟩ : {c : ℝ // 0 ≤ c}) • (pgl2 ℝ).coroot 0 := by
    show _ = (1 / 2 : ℝ) * (pgl2 ℝ).coroot 0
    rw [coroot_apply]; norm_num
  show (1 : ℝ) - 0 ∈ _
  rw [he]
  exact Submodule.smul_mem _ _ h2

/-- Non-instance on `a = ℝ`: `1 ≰_B 0`.
Catalogue: nt-not-dominance-order-relative-to-a-chamber. -/
theorem not_corootConeLE_one_zero : ¬ (pgl2Base ℝ).CorootConeLE (1 : ℝ) 0 := fun h => by
  have := nonneg_of_mem_hull _ h
  norm_num at this

/-- On `X_*(A) = ℤ` (integral coefficients): `0 ≰_B 1` for `PGL₂`.
Catalogue: nt-not-dominance-order-relative-to-a-chamber. -/
theorem not_corootConeLE_int_zero_one : ¬ (pgl2Base ℤ).CorootConeLE (0 : ℤ) 1 := fun h => by
  have := even_of_mem_hull _ h
  norm_num at this

theorem mem_hull_int_iff {N : Type*} [AddCommGroup N] (s : Set N) (x : N) :
    x ∈ PointedCone.hull ℤ s ↔ x ∈ AddSubmonoid.closure s := by
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy => exact AddSubmonoid.subset_closure hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul c y _ hy =>
      obtain ⟨c, hc⟩ := c
      lift c to ℕ using hc
      show (c : ℤ) • y ∈ _
      rw [natCast_zsmul]
      exact nsmul_mem hy c
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy => exact Submodule.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz

/-- Agreement, in general: on `X_*(A)` (`R = ℤ`), `≤_B` is the existing `CoweightDominanceLE`.
Catalogue: nt-not-dominance-order-relative-to-a-chamber. -/
theorem corootConeLE_iff_coweightDominanceLE {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (x y : N) :
    b.CorootConeLE x y ↔ b.CoweightDominanceLE x y :=
  mem_hull_int_iff _ _

/-- Agreement: for `M = A`, `π_A` is Mathlib's quotient map `a → a ⧸ a^A`.
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m. -/
theorem leviProjection_borel_apply (x : ℝ) :
    (pgl2 ℝ).leviProjection {0} x = Submodule.Quotient.mk x := rfl

/-- `M = A`, `P = B`: `π_M(0) ≤_P π_M(1)`.
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m. -/
theorem parabolicDominanceLE_borel : (pgl2 ℝ).ParabolicDominanceLE {0}
    ((pgl2 ℝ).leviProjection {0} 0) ((pgl2 ℝ).leviProjection {0} 1) := by
  unfold RootPairing.ParabolicDominanceLE
  have h0 : (0 : Fin 2) ∈ (pgl2 ℝ).unipotentRadicalRootSet {0} := by
    rw [unip_zero]; exact mem_singleton 0
  have h2 : (pgl2 ℝ).leviProjection {0} ((pgl2 ℝ).coroot 0) ∈ PointedCone.hull ℝ
      ((pgl2 ℝ).leviProjection {0} '' ((pgl2 ℝ).coroot '' (pgl2 ℝ).unipotentRadicalRootSet {0})) :=
    PointedCone.subset_hull ⟨_, ⟨0, h0, rfl⟩, rfl⟩
  have he : (pgl2 ℝ).leviProjection {0} 1 - (pgl2 ℝ).leviProjection {0} 0 =
      (⟨1 / 2, by norm_num⟩ : {c : ℝ // 0 ≤ c}) •
        (pgl2 ℝ).leviProjection {0} ((pgl2 ℝ).coroot 0) := by
    show _ = (1 / 2 : ℝ) • (pgl2 ℝ).leviProjection {0} ((pgl2 ℝ).coroot 0)
    rw [← map_sub, ← map_smul, coroot_apply]; norm_num
  rw [he]
  exact Submodule.smul_mem _ _ h2

/-- Non-instance: `π_M(1) ≰_P π_M(0)` (`M = A`, `P = B`; `a_A = a`).
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m. -/
theorem not_parabolicDominanceLE_borel : ¬ (pgl2 ℝ).ParabolicDominanceLE {0}
    ((pgl2 ℝ).leviProjection {0} 1) ((pgl2 ℝ).leviProjection {0} 0) := by
  have hle : (pgl2 ℝ).leviCorootSpan {0} ≤ LinearMap.ker LinearMap.id := by
    rw [RootPairing.leviCorootSpan, leviRootSet_zero, image_empty, Submodule.span_empty]
    exact bot_le
  let f : (ℝ ⧸ (pgl2 ℝ).leviCorootSpan {0}) →ₗ[ℝ] ℝ :=
    Submodule.liftQ _ LinearMap.id hle
  have hfπ : ∀ x, f ((pgl2 ℝ).leviProjection {0} x) = x := fun x => rfl
  intro h
  have key : ∀ q ∈ PointedCone.hull ℝ ((pgl2 ℝ).leviProjection {0} ''
      ((pgl2 ℝ).coroot '' (pgl2 ℝ).unipotentRadicalRootSet {0})), 0 ≤ f q := by
    intro q hq
    induction hq using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨_, ⟨i, hi, rfl⟩, rfl⟩ := hy
      rw [unip_zero, mem_singleton_iff] at hi
      subst hi
      rw [hfπ]
      show (0 : ℝ) ≤ 2
      norm_num
    | zero => simp
    | add x y _ _ hx hy => rw [map_add]; exact add_nonneg hx hy
    | smul c x _ hx =>
      show 0 ≤ f ((c : ℝ) • x)
      rw [map_smul, smul_eq_mul]
      exact mul_nonneg c.2 hx
  have := key _ h
  rw [map_sub, hfπ, hfπ] at this
  norm_num at this

/-- Degenerate (`P = G`): `a_G = 0` for `PGL₂`, so `π_G(1) ≤_G π_G(0)`.
Catalogue: nt-not-the-partial-order-p-on-a-m-and-the-canonical-surjection-m. -/
theorem parabolicDominanceLE_univ : (pgl2 ℝ).ParabolicDominanceLE univ
    ((pgl2 ℝ).leviProjection univ 1) ((pgl2 ℝ).leviProjection univ 0) := by
  unfold RootPairing.ParabolicDominanceLE
  have h : (pgl2 ℝ).leviProjection univ 0 - (pgl2 ℝ).leviProjection univ 1 = 0 := by
    rw [← map_sub, RootPairing.leviProjection, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
      RootPairing.leviCorootSpan, leviRootSet_univ]
    have hc : (0 : ℝ) - 1 = (-1 / 2 : ℝ) • (pgl2 ℝ).coroot 0 := by rw [coroot_apply]; norm_num
    rw [hc]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, mem_univ _, rfl⟩)
  rw [h]
  exact zero_mem _

/-- `1 ∈ X_*(A) = ℤ` is dominant for `PGL₂`.
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a. -/
theorem isDominantCocharacter_one : (pgl2Base ℤ).IsDominantCocharacter (1 : ℤ) := by
  intro i hi
  have hi' : i = 0 := Finset.mem_singleton.mp hi
  subst hi'
  show (0 : ℤ) ≤ (pgl2 ℤ).toLinearMap ((pgl2 ℤ).root 0) 1
  rw [pairing_root]; norm_num

/-- Integral coefficients: `0 ≰ 1` on `X_*(A) = ℤ` for `PGL₂` (`α^∨ = 2`).
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a. -/
theorem not_cocharacterLE_zero_one : ¬ (pgl2Base ℤ).CocharacterLE 0 (1 : ℤ) := fun h => by
  have h' : (1 : ℤ) - 0 ∈ AddSubmonoid.closure ((pgl2 ℤ).coroot '' {i | (pgl2Base ℤ).IsPos i}) := h
  have hev : ∀ x ∈ AddSubmonoid.closure ((pgl2 ℤ).coroot '' {i | (pgl2Base ℤ).IsPos i}),
      Even x := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨i, hi, rfl⟩ := hy
      rw [mem_ofPred_eq, isPos_iff] at hi
      subst hi
      show Even (2 : ℤ)
      exact even_two
    | zero => exact Even.zero
    | add y z _ _ hy hz => exact hy.add hz
  have := hev _ h'
  norm_num at this

/-- `ν ≤ µ` implies `ν`, `µ` have the same image in `Λ_G = X_*(A)/⟨coroots⟩` (§8.3).
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a. -/
theorem cocharacterLE_mkQ_eq {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) {ν μ : N} (h : b.CocharacterLE ν μ) :
    (Submodule.span ℤ (range P.coroot)).mkQ ν = (Submodule.span ℤ (range P.coroot)).mkQ μ := by
  rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
  have h' : μ - ν ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i}) := h
  have hs : μ - ν ∈ Submodule.span ℤ (range P.coroot) :=
    (AddSubmonoid.closure_le (S := (Submodule.span ℤ (range P.coroot)).toAddSubmonoid)).mpr
      (by rintro _ ⟨i, -, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩) h'
  rw [← neg_sub]
  exact Submodule.neg_mem _ hs

/-- `0 ≤ 2 = α^∨` on `X_*(A) = ℤ` for `PGL₂`: the integral order relates a pair.
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a. -/
theorem cocharacterLE_zero_two : (pgl2Base ℤ).CocharacterLE 0 (2 : ℤ) := by
  show (2 : ℤ) - 0 ∈ AddSubmonoid.closure ((pgl2 ℤ).coroot '' {i | (pgl2Base ℤ).IsPos i})
  rw [sub_zero, show (2 : ℤ) = (pgl2 ℤ).coroot 0 from rfl]
  exact AddSubmonoid.subset_closure ⟨0, isPos_zero ℤ, rfl⟩

theorem rootForm_root_self_pos {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (j : ι) : 0 < P.RootForm (P.root j) (P.root j) := by
  rw [P.rootForm_root_self]
  calc (0 : ℤ) < P.pairing j j * P.pairing j j := by rw [P.pairing_same]; norm_num
    _ ≤ _ := Finset.single_le_sum (fun k _ => mul_self_nonneg (P.pairing j k)) (Finset.mem_univ j)

/-- The coroot of a root positive for `b` is a nonnegative integral combination of the simple
coroots (`c_i α_i^∨ = 2 Pol(α_i)` with `c_i > 0`, SGA3 XXI 1.2.1). -/
theorem coroot_mem_closure_support_of_isPos {ι M N : Type*} [Finite ι] [AddCommGroup M]
    [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base) {i : ι} (hi : b.IsPos i) :
    P.coroot i ∈ AddSubmonoid.closure (P.coroot '' b.support) := by
  have := Fintype.ofFinite ι
  obtain ⟨g, -, hg | hg⟩ := b.flip.exists_root_eq_sum_nat_or_neg i
  · change P.coroot i = ∑ j ∈ b.support, g j • P.coroot j at hg
    rw [hg]
    exact AddSubmonoid.sum_mem _ fun j hj =>
      AddSubmonoid.nsmul_mem _ (AddSubmonoid.subset_closure (mem_image_of_mem _ hj)) _
  exfalso
  change P.coroot i = -∑ j ∈ b.support, g j • P.coroot j at hg
  obtain ⟨f, -, hf | hf⟩ := b.exists_root_eq_sum_nat_or_neg i
  swap
  · have hroot : P.root i = ∑ j ∈ b.support, (-(f j : ℤ)) • P.root j := by
      rw [hf]; simp only [neg_smul, natCast_zsmul, Finset.sum_neg_distrib]
    have h1 := b.height_eq_sum hroot
    rw [RootPairing.Base.isPos_iff, h1] at hi
    have : ∑ j ∈ b.support, (-(f j : ℤ)) ≤ 0 := Finset.sum_nonpos fun j _ ↦ by simp
    omega
  set c : ι → ℤ := fun j => P.RootForm (P.root j) (P.root j) with hc
  have hpos : ∀ j, 0 < c j := fun j => rootForm_root_self_pos P j
  have e1 : c i • P.coroot i = ∑ j ∈ b.support, ((f j : ℤ) * c j) • P.coroot j := by
    rw [hc, P.rootForm_self_smul_coroot, hf, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_nsmul, smul_comm, ← P.rootForm_self_smul_coroot, ← natCast_zsmul, smul_smul]
  have e2 : c i • P.coroot i = ∑ j ∈ b.support, (-(c i * g j)) • P.coroot j := by
    rw [hg, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← natCast_zsmul, smul_smul, neg_smul]
  have hcoef := linearIndepOn_finset_iffₛ.mp b.linearIndepOn_coroot _ _ (e1.symm.trans e2)
  have hf0 : ∀ j ∈ b.support, f j = 0 := fun j hj => by
    have h := hcoef j hj
    have hcj := hpos j
    have hci := hpos i
    have : (0 : ℤ) ≤ c i * g j := mul_nonneg hci.le (Int.natCast_nonneg _)
    have : (f j : ℤ) * c j = 0 := le_antisymm (by linarith)
      (mul_nonneg (Int.natCast_nonneg _) hcj.le)
    exact_mod_cast (mul_eq_zero.mp this).resolve_right hcj.ne'
  refine P.ne_zero i ?_
  rw [hf]
  exact Finset.sum_eq_zero fun j hj => by rw [hf0 j hj, zero_smul]

/-- Agreement with §8.3: `ν ≤ µ` iff `µ - ν` is a nonnegative integral combination of the simple
coroots (the source's definition; `CocharacterLE` uses the positive coroots).
Catalogue: nt-def-dominant-cocharacters-and-the-partial-order-on-x-a. -/
theorem cocharacterLE_iff_simple {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} (b : P.Base) (ν μ : N) :
    b.CocharacterLE ν μ ↔ μ - ν ∈ AddSubmonoid.closure (P.coroot '' (b.support : Set ι)) := by
  have h : AddSubmonoid.closure (P.coroot '' {i | b.IsPos i}) =
      AddSubmonoid.closure (P.coroot '' (b.support : Set ι)) :=
    le_antisymm
      (AddSubmonoid.closure_le.mpr (by
        rintro _ ⟨i, hi, rfl⟩
        exact coroot_mem_closure_support_of_isPos b hi))
      (AddSubmonoid.closure_mono (image_mono fun _ hi => b.isPos_of_mem_support hi))
  show μ - ν ∈ AddSubmonoid.closure (P.coroot '' {i | b.IsPos i}) ↔ _
  rw [h]

theorem hull_inner_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {s t : Set V} (h : ∀ x ∈ s, ∀ y ∈ t, 0 ≤ inner ℝ x y) :
    ∀ u ∈ PointedCone.hull ℝ s, ∀ w ∈ PointedCone.hull ℝ t, 0 ≤ inner ℝ u w := by
  intro u hu w hw
  induction hu using Submodule.span_induction with
  | mem x hx =>
    induction hw using Submodule.span_induction with
    | mem y hy => exact h x hx y hy
    | zero => simp
    | add y z _ _ hy hz => rw [inner_add_right]; exact add_nonneg hy hz
    | smul c y _ hy =>
      show 0 ≤ inner ℝ x ((c : ℝ) • y)
      rw [real_inner_smul_right]; exact mul_nonneg c.2 hy
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_left]; exact add_nonneg hx hy
  | smul c x _ hx =>
    show 0 ≤ inner ℝ ((c : ℝ) • x) w
    rw [real_inner_smul_left]; exact mul_nonneg c.2 hx

section Euclidean

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  (o : ObtuseBasis ι V)

/-- `(v_i, v_j^*) = δ_{ij}`: the dual basis is dual.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem inner_basis_dualBasis (i j : ι) :
    inner ℝ (o.basis i) (o.dualBasis j) = if i = j then 1 else 0 := by
  rw [real_inner_comm]
  exact LinearMap.BilinForm.apply_dualBasis_left (B := innerₗ V)
    ⟨fun x hx => inner_self_eq_zero.mp (hx x), fun y hy => inner_self_eq_zero.mp (hy y)⟩
    o.basis j i

/-- Half of the duality of `C` and `D`: `(u, w) ≥ 0` for `u ∈ D`, `w ∈ C`.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem coneD_coneC_nonneg : ∀ u ∈ o.coneD, ∀ w ∈ o.coneC, 0 ≤ inner ℝ u w := by
  unfold ObtuseBasis.coneD ObtuseBasis.coneC
  exact hull_inner_nonneg (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [inner_basis_dualBasis]; split_ifs <;> norm_num)

/-- Degenerate: `V_∅ = 0`.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem subspace_empty : o.subspace ∅ = ⊥ := by
  rw [ObtuseBasis.subspace, image_empty, Submodule.span_empty]

/-- `V_{1,…,n} = V`.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem subspace_univ : o.subspace univ = ⊤ := by
  rw [ObtuseBasis.subspace, image_univ]
  exact o.dualBasis.span_eq

/-- `C_{1,…,n} = C`.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem coneCI_univ : o.coneCI univ = o.coneC := by
  rw [ObtuseBasis.coneCI, image_univ]; rfl

theorem inner_basis_eq_zero_of_mem_coneCI {I : Set ι} {i : ι} (hi : i ∉ I) {w : V}
    (hw : w ∈ o.coneCI I) : inner ℝ (o.basis i) w = 0 := by
  unfold ObtuseBasis.coneCI at hw
  induction hw using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [inner_basis_dualBasis, if_neg (fun h : i = j => hi (h ▸ hj))]
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right, hx, hy, add_zero]
  | smul c x _ hx =>
    show inner ℝ (o.basis i) ((c : ℝ) • x) = 0
    rw [real_inner_smul_right, hx, mul_zero]

variable [FiniteDimensional ℝ V]

/-- `{π_I v_i}` is dual to `{v_j^*}` on `V_I`: `(π_I v_i, v_j^*) = δ_{ij}` for `j ∈ I`.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem inner_proj_basis_dualBasis (I : Set ι) (i : ι) {j : ι} (hj : j ∈ I) :
    inner ℝ (o.proj I (o.basis i)) (o.dualBasis j) = if i = j then 1 else 0 := by
  have hmem : o.dualBasis j ∈ o.subspace I := Submodule.subset_span ⟨j, hj, rfl⟩
  calc inner ℝ (o.proj I (o.basis i)) (o.dualBasis j)
      = inner ℝ ((o.subspace I).orthogonalProjectionOnto (o.basis i))
          (⟨o.dualBasis j, hmem⟩ : o.subspace I) := rfl
    _ = inner ℝ (o.basis i) (o.dualBasis j) :=
      Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right _ _
    _ = _ := inner_basis_dualBasis o i j

/-- `D_I ⊆ V_I`.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem mem_subspace_of_mem_coneDI (I : Set ι) {u : V} (hu : u ∈ o.coneDI I) :
    u ∈ o.subspace I := by
  unfold ObtuseBasis.coneDI at hu
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, -, rfl⟩ := hx
    exact Submodule.coe_mem ((o.subspace I).orthogonalProjectionOnto (o.basis i))
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul c x _ hx => exact Submodule.smul_mem _ (c : ℝ) hx

/-- `C_I ⊆ V_I`, and `C_I`, `D_I` pair nonnegatively.
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem coneCI_le_subspace_and_nonneg (I : Set ι) :
    (∀ w ∈ o.coneCI I, w ∈ o.subspace I) ∧
      ∀ u ∈ o.coneDI I, ∀ w ∈ o.coneCI I, 0 ≤ inner ℝ u w := by
  refine ⟨fun w hw => ?_, ?_⟩
  · unfold ObtuseBasis.coneCI at hw
    induction hw using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ (c : ℝ) hx
  · unfold ObtuseBasis.coneDI ObtuseBasis.coneCI
    exact hull_inner_nonneg (by
      rintro _ ⟨i, -, rfl⟩ _ ⟨j, hj, rfl⟩
      rw [inner_proj_basis_dualBasis o I i hj]; split_ifs <;> norm_num)

/-- `D_{1,…,n} = D` (`π_{1,…,n} = id`).
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem coneDI_univ : o.coneDI univ = o.coneD := by
  have h : ∀ v, o.proj univ v = v := fun v =>
    Submodule.starProjection_eq_self_iff.mpr (by rw [subspace_univ]; trivial)
  simp only [ObtuseBasis.coneDI, h, image_univ]
  rfl

end Euclidean

/-- The vectors `1`, `-1 + i` of `ℂ = ℝ²`, with `(1, -1 + i) = -1`. -/
def vecC : Fin 2 → ℂ := ![1, -1 + Complex.I]

theorem vecC_linearIndependent : LinearIndependent ℝ vecC := by
  rw [vecC, LinearIndependent.pair_iff]
  intro s t h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp at h1 h2
  constructor <;> linarith

/-- The basis `1`, `-1 + i` of `ℂ` over `ℝ`. -/
def basisC : Module.Basis (Fin 2) ℝ ℂ :=
  basisOfLinearIndependentOfCardEqFinrank vecC_linearIndependent (by simp)

/-- The motivating example of §11.1 (the `v_i` are the simple roots of a root system): the simple
roots `α = 1` (short) and `β = -1 + i` (long) of `B₂` in `ℂ = ℝ²`, with `(α, β) = -1 ≤ 0`.
See more: clay-harmonic-analysis-trace-formula, §11.1, unnumbered (pdf p. 448).
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
def obtuseBasisC : ObtuseBasis (Fin 2) ℂ where
  basis := basisC
  inner_nonpos i j hij := by
    fin_cases i <;> fin_cases j <;>
      first | exact absurd rfl hij | norm_num [basisC, vecC, Complex.inner]

theorem inner_basisC_zero_one : inner ℝ (basisC 0) (basisC 1) = -1 := by
  norm_num [basisC, vecC, Complex.inner]

theorem inner_basisC_one_zero : inner ℝ (basisC 1) (basisC 0) = -1 := by
  rw [real_inner_comm, inner_basisC_zero_one]

/-- Instance: `1`, `-1 + i` is an obtuse basis of `ℂ = ℝ²`, with a strictly negative pairing; the
law `(v_i, v_j) ≤ 0` is discharged here, on the pairings `-1`.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem exists_obtuseBasis_inner_neg :
    ∃ o : ObtuseBasis (Fin 2) ℂ, inner ℝ (o.basis 0) (o.basis 1) < 0 := by
  refine ⟨⟨basisC, fun i j hij => ?_⟩, by rw [inner_basisC_zero_one]; norm_num⟩
  fin_cases i <;> fin_cases j
  · exact absurd rfl hij
  · rw [Fin.zero_eta, Fin.mk_one, inner_basisC_zero_one]; norm_num
  · rw [Fin.zero_eta, Fin.mk_one, inner_basisC_one_zero]; norm_num
  · exact absurd rfl hij

theorem basisC_apply (i : Fin 2) : basisC i = vecC i := by
  rw [basisC, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem obtuseBasisC_dualBasis_zero : obtuseBasisC.dualBasis 0 = 1 + Complex.I := by
  refine InnerProductSpace.ext_inner_left_basis obtuseBasisC.basis fun i => ?_
  rw [inner_basis_dualBasis]
  fin_cases i <;> norm_num [obtuseBasisC, basisC_apply, vecC, Complex.inner]

theorem obtuseBasisC_dualBasis_one : obtuseBasisC.dualBasis 1 = Complex.I := by
  refine InnerProductSpace.ext_inner_left_basis obtuseBasisC.basis fun i => ?_
  rw [inner_basis_dualBasis]
  fin_cases i <;> norm_num [obtuseBasisC, basisC_apply, vecC, Complex.inner]

/-- `C ≠ ⊥`: `i = v_2^* ∈ C` for the obtuse basis `1, -1 + i` of `ℂ`.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem I_mem_coneC_obtuseBasisC : Complex.I ∈ obtuseBasisC.coneC := by
  rw [← obtuseBasisC_dualBasis_one]
  exact PointedCone.subset_hull ⟨1, rfl⟩

/-- `C ≠ V`: `1 ∉ C` for the obtuse basis `1, -1 + i` of `ℂ` (`(v_2, 1) = -1 < 0`, `v_2 ∈ D`).
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem one_notMem_coneC_obtuseBasisC : (1 : ℂ) ∉ obtuseBasisC.coneC := fun h => by
  have := coneD_coneC_nonneg obtuseBasisC _ (PointedCone.subset_hull ⟨1, rfl⟩) _ h
  norm_num [obtuseBasisC, basisC_apply, vecC, Complex.inner] at this

/-- `D ≠ ⊥`: `i = v_1 + v_2 ∈ D` for the obtuse basis `1, -1 + i` of `ℂ`.
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem I_mem_coneD_obtuseBasisC : Complex.I ∈ obtuseBasisC.coneD := by
  have h : Complex.I = obtuseBasisC.basis 0 + obtuseBasisC.basis 1 := by
    simp [obtuseBasisC, basisC_apply, vecC]
  rw [h]
  exact add_mem (PointedCone.subset_hull ⟨0, rfl⟩) (PointedCone.subset_hull ⟨1, rfl⟩)

/-- `D ≠ V`: `-1 ∉ D` for the obtuse basis `1, -1 + i` of `ℂ` (`(-1, v_1^*) = -1 < 0`).
Catalogue: nt-con-abstract-set-up-a-euclidean-space-with-a-pairwise-non-positi. -/
theorem neg_one_notMem_coneD_obtuseBasisC : (-1 : ℂ) ∉ obtuseBasisC.coneD := fun h => by
  have := coneD_coneC_nonneg obtuseBasisC _ h _ (PointedCone.subset_hull ⟨0, rfl⟩)
  rw [obtuseBasisC_dualBasis_zero] at this
  norm_num [Complex.inner] at this

/-- A proper `I = {1}` (index `0`) for the obtuse basis `1, -1 + i` of `ℂ`: `i = v_2^* ∈ C`, but
`i ∉ C_{\{1\}}` (`(v_2, ·)` vanishes on `C_{\{1\}}`).
Catalogue: nt-con-the-subspaces-v-i-of-v-their-induced-euclidean-structure-and. -/
theorem I_notMem_coneCI_zero_obtuseBasisC : Complex.I ∉ obtuseBasisC.coneCI {0} := fun h => by
  have := inner_basis_eq_zero_of_mem_coneCI obtuseBasisC (i := 1) (by simp) h
  norm_num [obtuseBasisC, basisC_apply, vecC, Complex.inner] at this

end ParabolicLeviChamberSanity
