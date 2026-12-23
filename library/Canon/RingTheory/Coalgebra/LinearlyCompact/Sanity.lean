import Canon.RingTheory.Coalgebra.LinearlyCompact
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.MvPowerSeries.LinearTopology
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.ZMod

open CategoryTheory Topology
open scoped MvPowerSeries.WithPiTopology PowerSeries.WithPiTopology

/-- A compact Hausdorff linearly topologised vector space is linearly compact: closed affine
subspaces are closed sets, and compactness is the finite intersection property for closed sets.
(With `𝔽₂⟦X⟧ = 𝔽₂^ℕ` below this gives an infinite-dimensional linearly compact algebra.)
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem IsLinearlyCompact.of_compactSpace {κ V : Type*} [Field κ] [AddCommGroup V] [Module κ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [IsLinearTopology κ V] [T2Space V]
    [CompactSpace V] : IsLinearlyCompact κ V where
  nonempty_iInter_of_finite 𝒮 hcl hfin := by
    classical
    obtain ⟨p, -, hp⟩ := isCompact_univ.inter_iInter_nonempty
      (fun s : 𝒮 ↦ ((s : AffineSubspace κ V) : Set V)) (fun s ↦ hcl s s.2) fun u ↦ by
        obtain ⟨p, hp⟩ := hfin (u.image Subtype.val) fun x hx ↦ by
          obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hx
          exact y.2
        refine ⟨p, Set.mem_univ p, Set.mem_iInter₂.2 fun i hi ↦ ?_⟩
        exact Set.mem_iInter₂.1 hp i.1 (Finset.mem_image_of_mem _ hi)
    exact ⟨p, Set.mem_iInter₂.2 fun s hs ↦ Set.mem_iInter.1 hp ⟨s, hs⟩⟩

/-- `ℚ` with the discrete topology. -/
def DiscreteRat : Type := ℚ

/-- The field structure of `DiscreteRat` is that of `ℚ`. -/
instance : Field DiscreteRat := inferInstanceAs (Field ℚ)

/-- `DiscreteRat` carries the discrete topology. -/
instance : TopologicalSpace DiscreteRat := ⊥

/-- `DiscreteRat` is discrete. -/
instance : DiscreteTopology DiscreteRat := ⟨rfl⟩

/-- `ℚ` with the indiscrete topology. -/
def IndiscreteRat : Type := ℚ

/-- The field structure of `IndiscreteRat` is that of `ℚ`. -/
instance : Field IndiscreteRat := inferInstanceAs (Field ℚ)

/-- `IndiscreteRat` carries the indiscrete topology. -/
instance : TopologicalSpace IndiscreteRat := ⊤

/-- Every map into an indiscrete space is continuous. -/
instance : IsTopologicalAddGroup IndiscreteRat where
  continuous_add := continuous_top
  continuous_neg := continuous_top

/-- The finitely supported sequences `ℕ →₀ ℚ` with the discrete topology. -/
def DiscreteFinsupp : Type := ℕ →₀ ℚ

/-- The additive group of `DiscreteFinsupp` is that of `ℕ →₀ ℚ`. -/
noncomputable instance : AddCommGroup DiscreteFinsupp := inferInstanceAs (AddCommGroup (ℕ →₀ ℚ))

/-- The `ℚ`-vector space structure of `DiscreteFinsupp` is that of `ℕ →₀ ℚ`. -/
noncomputable instance : Module ℚ DiscreteFinsupp := inferInstanceAs (Module ℚ (ℕ →₀ ℚ))

/-- `DiscreteFinsupp` carries the discrete topology. -/
instance : TopologicalSpace DiscreteFinsupp := ⊥

/-- `DiscreteFinsupp` is discrete. -/
instance : DiscreteTopology DiscreteFinsupp := ⟨rfl⟩

/-- A finitely supported sequence, as a point of `DiscreteFinsupp`. -/
def DiscreteFinsupp.of (f : ℕ →₀ ℚ) : DiscreteFinsupp := f

/-- The finitely supported sequence underlying a point of `DiscreteFinsupp`. -/
def DiscreteFinsupp.toFinsupp (f : DiscreteFinsupp) : ℕ →₀ ℚ := f

/-- The affine subspace of sequences equal to `1` at every index `< n`. -/
def DiscreteFinsupp.onesBelow (n : ℕ) : AffineSubspace ℚ DiscreteFinsupp where
  carrier := {f | ∀ i < n, f.toFinsupp i = 1}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ h₁ h₂ h₃ i hi := by
    change (c • (p₁.toFinsupp - p₂.toFinsupp) + p₃.toFinsupp) i = 1
    simp [h₁ i hi, h₂ i hi, h₃ i hi]

/-- The linear topology of `𝔽₂⟦X⟧`: its open ideals are open `𝔽₂`-subspaces. -/
instance : IsLinearTopology (ZMod 2) (PowerSeries (ZMod 2)) :=
  IsLinearTopology.mk_of_hasBasis' (ZMod 2) MvPowerSeries.LinearTopology.hasBasis_nhds_zero
    fun J c f hf ↦ by
      rw [Algebra.smul_def]
      exact J.mul_mem_left _ _ hf

/-- `𝔽₂⟦X⟧ = 𝔽₂^ℕ` is compact. -/
instance : CompactSpace (PowerSeries (ZMod 2)) :=
  inferInstanceAs (CompactSpace ((Unit →₀ ℕ) → ZMod 2))

/-- The augmentation `𝔽₂⟦X⟧ → 𝔽₂`, `f ↦ f(0)`, a continuous algebra homomorphism. -/
noncomputable def PowerSeries.augmentation : PowerSeries (ZMod 2) →A[ZMod 2] ZMod 2 where
  toRingHom := PowerSeries.constantCoeff
  commutes' r := by simp
  cont := PowerSeries.WithPiTopology.continuous_constantCoeff (ZMod 2)

namespace IsLinearlyCompact

/-- A discrete line is linearly compact: `ℚ` over itself with the discrete topology (which is
not compact, `ℚ` being infinite).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem discreteRat : IsLinearlyCompact DiscreteRat DiscreteRat where
  nonempty_iInter_of_finite 𝒮 _ hfin := by
    classical
    by_cases h : ∃ s ∈ 𝒮, ∃ p ∈ s, s.direction = ⊥
    · obtain ⟨s, hs, p, hp, hd⟩ := h
      refine ⟨p, Set.mem_iInter₂.2 fun t ht ↦ ?_⟩
      obtain ⟨q, hq⟩ := hfin {s, t} (by simp [Set.insert_subset_iff, hs, ht])
      simp only [Finset.set_biInter_insert, Finset.set_biInter_singleton] at hq
      have hqp := AffineSubspace.vsub_mem_direction hq.1 hp
      rw [hd, Submodule.mem_bot, vsub_eq_zero_iff_eq] at hqp
      exact hqp ▸ hq.2
    · push Not at h
      refine ⟨0, Set.mem_iInter₂.2 fun t ht ↦ ?_⟩
      obtain ⟨p, hp⟩ := hfin {t} (by simp [ht])
      simp only [Finset.set_biInter_singleton] at hp
      have htop : t.direction = ⊤ := (Ideal.eq_bot_or_top t.direction).resolve_left (h t ht p hp)
      have h0 := AffineSubspace.vadd_mem_of_mem_direction
        (htop ▸ Submodule.mem_top : (0 : DiscreteRat) -ᵥ p ∈ t.direction) hp
      rwa [vsub_vadd] at h0

/-- An infinite-dimensional discrete vector space is not linearly compact: the affine subspaces
`{f | f i = 1 for i < n}` of `ℕ →₀ ℚ` are closed and nested, and have empty intersection.
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem not_discreteFinsupp : ¬ IsLinearlyCompact ℚ DiscreteFinsupp := by
  classical
  intro h
  open DiscreteFinsupp in
  have hanti : ∀ m n, m ≤ n → (onesBelow n : Set DiscreteFinsupp) ⊆ onesBelow m :=
    fun m n hmn f hf i hi ↦ hf i (hi.trans_le hmn)
  have hmem : ∀ n, DiscreteFinsupp.of (∑ i ∈ Finset.range n, Finsupp.single i (1 : ℚ)) ∈
      DiscreteFinsupp.onesBelow n := fun n i hi ↦ by
    change (∑ j ∈ Finset.range n, Finsupp.single j (1 : ℚ)) i = 1
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, hi]
  obtain ⟨f, hf⟩ := h.nonempty_iInter_of_finite (Set.range DiscreteFinsupp.onesBelow)
    (fun _ _ ↦ isClosed_discrete _) fun F hF ↦ by
      obtain ⟨n, hn⟩ : ∃ n, ∀ s ∈ F,
          (DiscreteFinsupp.onesBelow n : Set DiscreteFinsupp) ⊆ s := by
        induction F using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | insert a F _ ih =>
          obtain ⟨m, rfl⟩ := hF (Finset.mem_coe.2 (Finset.mem_insert_self _ _))
          obtain ⟨n, hn⟩ := ih fun x hx ↦ hF (Finset.mem_coe.2 (Finset.mem_insert_of_mem hx))
          refine ⟨max m n, fun s hs ↦ ?_⟩
          rcases Finset.mem_insert.1 hs with rfl | hs
          · exact hanti _ _ (le_max_left _ _)
          · exact (hanti _ _ (le_max_right _ _)).trans (hn s hs)
      exact ⟨_, Set.mem_iInter₂.2 fun s hs ↦ hn s hs (hmem n)⟩
  set N := f.toFinsupp.support.sup id + 1
  have hN : f.toFinsupp N = 0 := Finsupp.notMem_support_iff.1 fun hk ↦ by
    exact Nat.not_succ_le_self _ (Finset.le_sup (f := id) hk)
  have h1 : f.toFinsupp N = 1 :=
    Set.mem_iInter₂.1 hf (DiscreteFinsupp.onesBelow (N + 1)) ⟨_, rfl⟩ N (Nat.lt_succ_self N)
  exact zero_ne_one (hN.symm.trans h1)

/-- A nonzero space with the indiscrete topology is not linearly compact: it is linearly
topologised and its only closed affine subspaces are `∅` and the whole space, but it is not
Hausdorff.
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem not_indiscreteRat : ¬ IsLinearlyCompact IndiscreteRat IndiscreteRat := by
  intro h
  have := h.toT2Space
  obtain ⟨U, V, hU, hV, h0, h1, hUV⟩ := t2_separation (zero_ne_one (α := IndiscreteRat))
  rcases (TopologicalSpace.isOpen_top_iff U).1 hU with rfl | rfl
  · exact h0
  · rcases (TopologicalSpace.isOpen_top_iff V).1 hV with rfl | rfl
    · exact h1
    · exact Set.univ_nonempty.ne_empty (Set.disjoint_univ.1 hUV)

end IsLinearlyCompact

/-- `𝔽₂⟦X⟧` with the topology of coefficientwise convergence (the product topology on `𝔽₂^ℕ`,
the dual of the divided-power coalgebra) is linearly compact. -/
instance : IsLinearlyCompact (ZMod 2) (PowerSeries (ZMod 2)) := .of_compactSpace

/-- `𝔽₂`, discrete and finite, is linearly compact over itself. -/
instance : IsLinearlyCompact (ZMod 2) (ZMod 2) := IsLinearlyCompact.of_compactSpace

/-- `𝔽₂⟦X⟧`, with the topology of coefficientwise convergence, is linearly compact over `𝔽₂`:
the linear dual of the divided-power coalgebra over `𝔽₂`, the kind of object the source's duality
`C ↦ C^∨` produces (Lurie, Elliptic Cohomology II, §1.3, p. 30). It is infinite-dimensional, not
discrete, and not a finite-dimensional space in disguise.
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem IsLinearlyCompact.powerSeriesZModTwo :
    IsLinearlyCompact (ZMod 2) (PowerSeries (ZMod 2)) :=
  inferInstance

namespace LinearlyCompactAlgCat

/-- `𝔽₂⟦X⟧`, with the topology of coefficientwise convergence, as an object of
`LinearlyCompactAlgCat 𝔽₂`: the linearly compact topological algebra dual to the divided-power
coalgebra over `𝔽₂` (Lurie, Elliptic Cohomology II, §1.3, p. 30).
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
noncomputable def powerSeriesZModTwo : LinearlyCompactAlgCat.{0, 0} (ZMod 2) :=
  of (ZMod 2) (PowerSeries (ZMod 2))

/-- The category of linearly compact algebras contains noncommutative objects: the discrete
matrix algebra `M₂(𝔽₂)` (dual of the matrix coalgebra), in which `E₀₁ E₁₀ ≠ E₁₀ E₀₁`.
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem exists_noncomm :
    ∃ (A : LinearlyCompactAlgCat.{0, 0} (ZMod 2)) (a b : A), a * b ≠ b * a := by
  have : IsLinearlyCompact (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)) :=
    IsLinearlyCompact.of_compactSpace
  refine ⟨of (ZMod 2) (Matrix (Fin 2) (Fin 2) (ZMod 2)), !![0, 1; 0, 0], !![0, 0; 1, 0], ?_⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- The augmentation `𝔽₂⟦X⟧ → 𝔽₂`, `f ↦ f(0)` (dual of the unit of the divided-power coalgebra),
is a morphism of linearly compact algebras, and it sends `1 + X` to `1`.
Catalogue: ht-def-linearly-compact-topological-vector-space-algebra. -/
theorem exists_augmentation :
    ∃ ε : of (ZMod 2) (PowerSeries (ZMod 2)) ⟶ of.{0, 0} (ZMod 2) (ZMod 2),
      DFunLike.coe (F := PowerSeries (ZMod 2) →A[ZMod 2] ZMod 2) ε (1 + PowerSeries.X) = 1 :=
  ⟨PowerSeries.augmentation, by
    change PowerSeries.constantCoeff (1 + PowerSeries.X) = (1 : ZMod 2)
    simp⟩

end LinearlyCompactAlgCat
