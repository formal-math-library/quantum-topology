import Canon.FundamentalGroup.Peripheral.Sanity
import Canon.Lemmas.FundamentalGroup.Peripheral
import Canon.Published3.Hyperbolic.PeripheralStructure

/-!
# Tests for `Published3.Hyperbolic.IsPeripheralStructure`

* The case of the source: for a 3-manifold with incompressible boundary the fundamental groups of
  suitable boundary components represent the peripheral structure.
* Characterisation: the groups that represent a peripheral structure are unique up to isomorphism
  and conjugation.
* Examples: the thickened torus, the product of a pair of pants with the circle and the 3-torus.
-/

namespace Published3.PeripheralStructureSanity

open Published3.Hyperbolic FundamentalGroup TopManifold
open scoped unitInterval

section

universe u

variable {N : Type u} [TopologicalSpace N] {x : N}

private theorem map_conj_one {G : Type*} [Group G] (K : Subgroup G) :
    K.map (MulAut.conj 1).toMonoidHom = K :=
  (congrArg (fun e : MulAut G => K.map e.toMonoidHom) (map_one _)).trans K.map_id

/-- The classes of a peripheral structure are conjugacy classes. -/
private theorem eq_setOf_map_conj {C : Set (Subgroup (FundamentalGroup N x))}
    (hC : C ∈ peripheralStructureB 3 N x) {K : Subgroup (FundamentalGroup N x)} (hK : K ∈ C) :
    C = {L | ∃ g : FundamentalGroup N x, L = K.map (MulAut.conj g).toMonoidHom} :=
  Set.ext fun _ => ⟨exists_eq_map_conj_of_mem_peripheralClasses hC hK, fun ⟨g, hg⟩ =>
    hg ▸ map_conj_mem_of_mem_peripheralClasses hC hK g⟩

/-- The case of the source. For a 3-manifold with incompressible boundary the fundamental groups of
suitable boundary components represent the peripheral structure. -/
theorem exists_isPeripheralStructure_boundary (x : N)
    (hN : ∀ a : boundary 3 N, Function.Injective
      (FundamentalGroup.map ⟨((↑) : boundary 3 N → N), continuous_subtype_val⟩ a)) :
    ∃ (ι : Type u) (a : ι → boundary 3 N) (γ : ∀ i, Path (a i : N) x),
      IsPeripheralStructure fun i => (fundamentalGroupMulEquivOfPath (γ i)).toMonoidHom.comp
        (FundamentalGroup.map ⟨((↑) : boundary 3 N → N), continuous_subtype_val⟩ (a i)) := by
  choose a γ h using fun C : {C // C ∈ peripheralStructureB 3 N x} => C.2
  have hmem (C : {C // C ∈ peripheralStructureB 3 N x}) :
      ((fundamentalGroupMulEquivOfPath (γ C)).toMonoidHom.comp (FundamentalGroup.map
        ⟨((↑) : boundary 3 N → N), continuous_subtype_val⟩ (a C))).range ∈ C.1 := by
    rw [h C]
    exact ⟨1, (MonoidHom.range_comp _ _).trans (map_conj_one _).symm⟩
  refine ⟨{C // C ∈ peripheralStructureB 3 N x}, a, γ, fun C => ?_, fun C => ⟨C.1, C.2, hmem C⟩,
    fun C hC => ⟨⟨C, hC⟩, hmem ⟨C, hC⟩, fun D hD => Subtype.ext ?_⟩⟩
  · exact (fundamentalGroupMulEquivOfPath (γ C)).injective.comp (hN (a C))
  · exact (eq_setOf_map_conj D.2 (hmem D)).trans (eq_setOf_map_conj hC hD).symm

/-- Characterisation. The groups that represent the peripheral structure are unique up to
isomorphism and conjugation: two families of them correspond to each other. -/
theorem exists_equiv {ι κ : Type*} {P : ι → Type*} {Q : κ → Type*} [∀ i, Group (P i)]
    [∀ j, Group (Q j)] {φ : ∀ i, P i →* FundamentalGroup N x}
    {ψ : ∀ j, Q j →* FundamentalGroup N x} (hφ : IsPeripheralStructure φ)
    (hψ : IsPeripheralStructure ψ) :
    ∃ e : ι ≃ κ, ∀ i, ∃ (f : P i ≃* Q (e i)) (g : FundamentalGroup N x),
      ∀ z, ψ (e i) (f z) = g * φ i z * g⁻¹ := by
  choose C hC hφC using hφ.exists_mem
  choose e he he' using fun i => hψ.existsUnique (C i) (hC i)
  have hinj : Function.Injective e := fun i i' h =>
    (hφ.existsUnique (C i) (hC i)).unique (hφC i) (by
      rw [eq_setOf_map_conj (hC i) (he i), h, ← eq_setOf_map_conj (hC i') (he i')]
      exact hφC i')
  have hsurj : Function.Surjective e := fun j => by
    obtain ⟨D, hD, hj⟩ := hψ.exists_mem j
    obtain ⟨i, hi, -⟩ := hφ.existsUnique D hD
    refine ⟨i, (he' i j ?_).symm⟩
    rwa [eq_setOf_map_conj (hC i) (hφC i), ← eq_setOf_map_conj hD hi]
  refine ⟨.ofBijective e ⟨hinj, hsurj⟩, fun i => ?_⟩
  obtain ⟨g, hg⟩ := exists_eq_map_conj_of_mem_peripheralClasses (hC i) (hφC i) (he i)
  refine ⟨((MonoidHom.ofInjective (hφ.injective i)).trans
    ((φ i).range.equivMapOfInjective _ (MulAut.conj g).injective)).trans
      ((MulEquiv.subgroupCongr hg.symm).trans (MonoidHom.ofInjective (hψ.injective (e i))).symm),
    g, fun z => ?_⟩
  exact MonoidHom.apply_ofInjective_symm (hψ.injective (e i)) _

/-- Property. There are as many groups as classes. -/
theorem natCard_eq_ncard {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)]
    {φ : ∀ i, P i →* FundamentalGroup N x} (h : IsPeripheralStructure φ) :
    Nat.card ι = (peripheralStructureB 3 N x).ncard := by
  choose C hC hφC using h.exists_mem
  refine Nat.card_congr (.ofBijective (fun i => (⟨C i, hC i⟩ : peripheralStructureB 3 N x))
    ⟨fun i i' hi => (h.existsUnique (C i) (hC i)).unique (hφC i) ?_, fun D => ?_⟩)
  · rw [show C i = C i' from congrArg Subtype.val hi]
    exact hφC i'
  · obtain ⟨i, hi, -⟩ := h.existsUnique D D.2
    exact ⟨i, Subtype.ext <|
      (eq_setOf_map_conj (hC i) (hφC i)).trans (eq_setOf_map_conj D.2 hi).symm⟩

end

/-- Example. For the thickened torus `T² × [0, 1]`, whose two boundary tori determine the same
class, the fundamental group itself represents the peripheral structure. -/
theorem isPeripheralStructure_thickenedTorus (x : (Circle × Circle) × I) :
    IsPeripheralStructure fun _ : Unit => MonoidHom.id (FundamentalGroup _ x) := by
  refine ⟨fun _ => Function.injective_id, fun _ => ⟨{⊤}, ?_, ?_⟩,
    fun C hC => ⟨(), ?_, fun _ _ => rfl⟩⟩
  · rw [peripheralStructure_thickenedTorus]
    rfl
  · exact MonoidHom.range_eq_top.2 Function.surjective_id
  · rw [peripheralStructure_thickenedTorus] at hC
    obtain rfl := hC
    exact MonoidHom.range_eq_top.2 Function.surjective_id

/-- Example. The fundamental group of the thickened torus, taken once for each boundary torus, does
not represent the peripheral structure. -/
theorem not_isPeripheralStructure_bool (x : (Circle × Circle) × I) :
    ¬ IsPeripheralStructure fun _ : Bool => MonoidHom.id (FundamentalGroup _ x) := fun h => by
  have := natCard_eq_ncard h
  rw [peripheralStructure_thickenedTorus, Set.ncard_singleton] at this
  simp at this

/-- Example. The trivial subgroup does not represent the peripheral structure of the thickened
torus. -/
theorem not_isPeripheralStructure_bot (x : (Circle × Circle) × I) :
    ¬ IsPeripheralStructure fun _ : Unit =>
      (⊥ : Subgroup (FundamentalGroup ((Circle × Circle) × I) x)).subtype := fun h => by
  obtain ⟨C, hC, h⟩ := h.exists_mem ()
  rw [peripheralStructure_thickenedTorus] at hC
  obtain rfl := hC
  rw [Subgroup.range_subtype] at h
  exact bot_ne_top_thickenedTorus x h

/-- Example. The peripheral structure of the product of a pair of pants with the circle is
represented by three groups. -/
theorem natCard_eq_three {x : {z : ℂ // ‖z‖ ≤ 3 ∧ 1 / 2 ≤ ‖z - 1‖ ∧ 1 / 2 ≤ ‖z + 1‖} × Circle}
    {ι : Type*} {P : ι → Type*} [∀ i, Group (P i)] {φ : ∀ i, P i →* FundamentalGroup _ x}
    (h : IsPeripheralStructure φ) : Nat.card ι = 3 :=
  (natCard_eq_ncard h).trans (ncard_peripheralStructure_pants_prod_circle x).2.2

/-- Example. The 3-torus has no boundary, and the empty family represents its peripheral
structure. -/
theorem isPeripheralStructure_threeTorus_iff {x : (Circle × Circle) × Circle} {ι : Type*}
    {P : ι → Type*} [∀ i, Group (P i)] {φ : ∀ i, P i →* FundamentalGroup _ x} :
    IsPeripheralStructure φ ↔ IsEmpty ι := by
  refine ⟨fun h => ⟨fun i => ?_⟩, fun _ => ⟨isEmptyElim, isEmptyElim, fun C hC => ?_⟩⟩
  · obtain ⟨C, hC, -⟩ := h.exists_mem i
    exact (peripheralStructure_threeTorus x).le hC
  · exact ((peripheralStructure_threeTorus x).le hC).elim

end Published3.PeripheralStructureSanity
